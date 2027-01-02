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
# Open Quantum Problem 47: Is there bound information?

**Problem:** In the classical secret-key agreement source model [Ma93], Alice, Bob, and an
eavesdropper Eve receive i.i.d. samples from a finite joint probability distribution $P_{ABE}$.
Using local operations and authenticated public communication (LOPC) observed by Eve, Alice and Bob
can distill secret key at an optimal asymptotic rate $S(A : B \| E)$ (the *secret key rate*).
Conversely, the *information of formation* (or *secret key cost*) $I_{\mathrm{form}}(A : B \mid E)$
is the minimum asymptotic rate of pre-shared secret key bits required for Alice and Bob to generate
$(A^n, B^n)$ by LOPC in such a way that Eve learns no more from the public transcript than from
$E^n$ [RW03].

Does there exist a finite bipartite joint probability distribution $P_{ABE}$ with
$$S(A : B \| E) = 0 \quad\text{and}\quad I_{\mathrm{form}}(A : B \mid E) > 0?$$
Such a distribution is said to contain *bound information*, the classical cryptographic analogue of
bound entanglement [GW00, GRW02].

Between $S(A : B \| E)$ and $I_{\mathrm{form}}(A : B \mid E)$ lie the *intrinsic conditional mutual
information* $I(A : B \downarrow E) := \inf_{E \to \bar{E}} I(A : B \mid \bar{E})$ [MW99] and the
*reduced intrinsic information*
$I(A : B \downarrow\downarrow E) := \inf_{P_{U \mid ABE}} (I(A : B \downarrow EU) + H(U))$ [RW03],
satisfying
$$S(A : B \| E) \le I(A : B \downarrow\downarrow E) \le I(A : B \downarrow E)
  \le I_{\mathrm{form}}(A : B \mid E).$$

Known partial results and related facts:
- Renner and Wolf [RW03] showed that the separation can be arbitrarily large *asymptotically*:
  there exist sequences of distributions with $I(A : B \downarrow E) > 1/2$ and
  $S(A : B \| E) \to 0$ (`bound_information.variants.asymptotic_gap`).
- Acín, Cirac, and Masanes [ACM04] proved that *multipartite* (tripartite) bound information exists
  and can be activated: they constructed an explicit distribution $P_1(A, B, C, E)$ from which no
  pair of honest parties can distill a secret key even with the help of the third party, yet the
  distribution cannot be created by tripartite LOPC (`bound_information.variants.tripartite`).
- The bipartite (two honest parties) existence question remains open, both in the information of
  formation formulation (`bound_information`) and in the original intrinsic-information formulation
  of Gisin and Wolf (`bound_information.variants.intrinsic_info`).
- The analogy with intrinsic information motivated the introduction of squashed entanglement on the
  quantum side [CW04].

*References:*
- Open Quantum Problems, Problem 47:
  <https://oqp.iqoqi.oeaw.ac.at/is-there-bound-information>
- Formal Conjectures issue #3464:
  <https://github.com/google-deepmind/formal-conjectures/issues/3464>
- [Ma93] U. M. Maurer, *Secret key agreement by public discussion from common information*,
  IEEE Trans. Inf. Theory 39(3), 733–742 (1993),
  [PDF](https://crypto.ethz.ch/publications/files/Maurer93.pdf).
- [MW99] U. M. Maurer and S. Wolf, *Unconditionally secure key agreement and the intrinsic
  conditional information*, IEEE Trans. Inf. Theory 45(2), 499–514 (1999),
  [PDF](https://crypto.ethz.ch/publications/files/MauWol99a.pdf).
- [GW00] N. Gisin and S. Wolf, *Linking classical and quantum key agreement: is there "bound
  information"?*, Advances in Cryptology — CRYPTO 2000, LNCS 1880, 482–500 (2000),
  [arXiv:quant-ph/0005042](https://arxiv.org/abs/quant-ph/0005042).
- [GRW02] N. Gisin, R. Renner and S. Wolf, *Linking classical and quantum key agreement: is there a
  classical analog to bound entanglement?*, Algorithmica 34, 389–412 (2002),
  [DOI](https://doi.org/10.1007/s00453-002-0975-4).
- [RW03] R. Renner and S. Wolf, *New bounds in secret-key agreement: the gap between formation and
  secrecy extraction*, Advances in Cryptology — EUROCRYPT 2003, LNCS 2656, 562–577 (2003),
  [PDF](https://crypto.ethz.ch/publications/files/RenWol03.pdf).
- [ACM04] A. Acín, J. I. Cirac and Ll. Masanes, *Multipartite bound information exists and can be
  activated*, Phys. Rev. Lett. 92, 107903 (2004),
  [arXiv:quant-ph/0311064](https://arxiv.org/abs/quant-ph/0311064).
- [CW04] M. Christandl and A. Winter, *Squashed entanglement: an additive entanglement measure*,
  J. Math. Phys. 45(3), 829–840 (2004),
  [arXiv:quant-ph/0308088](https://arxiv.org/abs/quant-ph/0308088).
-/

@[expose] public section

namespace OpenQuantumProblem47

noncomputable section

section InformationTheory

variable {α β γ γ' : Type*}

/-- A finite probability distribution is a nonnegative real-valued function summing to `1`. -/
def IsProbDist [Fintype α] (P : α → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- A finite classical stochastic channel (Markov kernel) $W(e' \mid e)$. -/
def IsChannel [Fintype γ'] (W : γ → γ' → ℝ) : Prop :=
  (∀ e e', 0 ≤ W e e') ∧ ∀ e, ∑ e', W e e' = 1

/-- Total variation distance $\frac{1}{2} \sum_x |P(x) - Q(x)|$. -/
def tvDist [Fintype α] (P Q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |P x - Q x|

/-- The Shannon entropy $H(P) = -\sum_x P(x) \log_2 P(x)$ in bits. -/
def shannonEntropy [Fintype α] (P : α → ℝ) : ℝ :=
  (∑ x, Real.negMulLog (P x)) / Real.log 2

/-- The marginal distribution $P_{AE}(a, e) = \sum_b P(a, b, e)$. -/
def marginalAE [Fintype β] (P : α × β × γ → ℝ) : α × γ → ℝ :=
  fun (a, e) => ∑ b, P (a, b, e)

/-- The marginal distribution $P_{BE}(b, e) = \sum_a P(a, b, e)$. -/
def marginalBE [Fintype α] (P : α × β × γ → ℝ) : β × γ → ℝ :=
  fun (b, e) => ∑ a, P (a, b, e)

/-- The marginal distribution $P_E(e) = \sum_{a, b} P(a, b, e)$. -/
def marginalE [Fintype α] [Fintype β] (P : α × β × γ → ℝ) : γ → ℝ :=
  fun e => ∑ a, ∑ b, P (a, b, e)

/-- The conditional mutual information
$I(A : B \mid E)_P = H(AE) + H(BE) - H(ABE) - H(E)$ in bits. -/
def condMutualInfo [Fintype α] [Fintype β] [Fintype γ] (P : α × β × γ → ℝ) : ℝ :=
  shannonEntropy (marginalAE P) + shannonEntropy (marginalBE P) -
    shannonEntropy P - shannonEntropy (marginalE P)

/-- Apply a stochastic channel $W : \gamma \to \gamma'$ to Eve's register, yielding
$(P_{AB\bar{E}})(a, b, \bar{e}) = \sum_e P(a, b, e) W(\bar{e} \mid e)$. -/
def applyChannelE [Fintype γ] (P : α × β × γ → ℝ) (W : γ → γ' → ℝ) : α × β × γ' → ℝ :=
  fun (a, b, e') => ∑ e, P (a, b, e) * W e e'

/-- The intrinsic conditional mutual information [MW99]:
$I(A : B \downarrow E)_P = \inf_{E \to \bar{E}} I(A : B \mid \bar{E})$,
where the infimum ranges over all finite output alphabets and stochastic channels
$W : \gamma \to \operatorname{Fin} m$. -/
def intrinsicInfo [Fintype α] [Fintype β] [Fintype γ] (P : α × β × γ → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (m : ℕ) (W : γ → Fin m → ℝ),
    IsChannel W ∧ v = condMutualInfo (applyChannelE P W)}

/-- Extend Eve's side information by an auxiliary random variable $U$ generated by a stochastic
channel $U : \alpha \times \beta \times \gamma \to \gamma'$. -/
def extendE (P : α × β × γ → ℝ) (U : α × β × γ → γ' → ℝ) : α × β × (γ × γ') → ℝ :=
  fun (a, b, e, u) => P (a, b, e) * U (a, b, e) u

/-- The marginal distribution of the output of a channel $U$ applied to a source $P$. -/
def channelOutputDist [Fintype α] (P : α → ℝ) (U : α → γ' → ℝ) : γ' → ℝ :=
  fun u => ∑ x, P x * U x u

/-- The reduced intrinsic information [RW03]:
$I(A : B \downarrow\downarrow E)_P = \inf_{P_{U \mid ABE}} (I(A : B \downarrow EU) + H(U))$. -/
def reducedIntrinsicInfo [Fintype α] [Fintype β] [Fintype γ] (P : α × β × γ → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (m : ℕ) (U : α × β × γ → Fin m → ℝ),
    IsChannel U ∧ v = intrinsicInfo (extendE P U) + shannonEntropy (channelOutputDist P U)}

/-- The $n$-fold i.i.d. distribution $P^{\otimes n}$ on
$(\operatorname{Fin} n \to \alpha) \times (\operatorname{Fin} n \to \beta) \times
(\operatorname{Fin} n \to \gamma)$. -/
def iidTripartite (P : α × β × γ → ℝ) (n : ℕ) :
    (Fin n → α) × (Fin n → β) × (Fin n → γ) → ℝ :=
  fun (a, b, e) => ∏ i, P (a i, b i, e i)

@[category API, AMS 60 94]
theorem IsProbDist.le_one [Fintype α] {P : α → ℝ} (hP : IsProbDist P) (x : α) : P x ≤ 1 := by
  calc P x ≤ ∑ y, P y := Finset.single_le_sum (fun y _ => hP.1 y) (Finset.mem_univ x)
    _ = 1 := hP.2

@[category API, AMS 60 94]
theorem isProbDist_applyChannelE [Fintype α] [Fintype β] [Fintype γ] [Fintype γ']
    {P : α × β × γ → ℝ} {W : γ → γ' → ℝ} (hP : IsProbDist P) (hW : IsChannel W) :
    IsProbDist (applyChannelE P W) := by
  refine ⟨fun ⟨a, b, e'⟩ => Finset.sum_nonneg fun e _ => mul_nonneg (hP.1 _) (hW.1 e e'), ?_⟩
  simp only [Fintype.sum_prod_type]
  calc ∑ a, ∑ b, ∑ e', ∑ e, P (a, b, e) * W e e'
      = ∑ a, ∑ b, ∑ e, ∑ e', P (a, b, e) * W e e' :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, P (a, b, e) * ∑ e', W e e' := by
          simp_rw [Finset.mul_sum]
    _ = ∑ a, ∑ b, ∑ e, P (a, b, e) := by simp [hW.2]
    _ = 1 := by simpa [Fintype.sum_prod_type] using hP.2

@[category API, AMS 60 94]
theorem isProbDist_extendE [Fintype α] [Fintype β] [Fintype γ] [Fintype γ']
    {P : α × β × γ → ℝ} {U : α × β × γ → γ' → ℝ} (hP : IsProbDist P) (hU : IsChannel U) :
    IsProbDist (extendE P U) := by
  refine ⟨fun ⟨a, b, e, u⟩ => mul_nonneg (hP.1 _) (hU.1 _ _), ?_⟩
  simp only [Fintype.sum_prod_type]
  change ∑ a, ∑ b, ∑ e, ∑ u, P (a, b, e) * U (a, b, e) u = 1
  simp_rw [← Finset.mul_sum, hU.2, mul_one]
  simpa [Fintype.sum_prod_type] using hP.2

@[category API, AMS 60 94]
theorem isProbDist_channelOutputDist [Fintype α] [Fintype γ']
    {P : α → ℝ} {U : α → γ' → ℝ} (hP : IsProbDist P) (hU : IsChannel U) :
    IsProbDist (channelOutputDist P U) := by
  refine ⟨fun u => Finset.sum_nonneg fun x _ => mul_nonneg (hP.1 x) (hU.1 x u), ?_⟩
  change ∑ u, ∑ x, P x * U x u = 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hU.2, mul_one]
  exact hP.2

@[category API, AMS 60 94]
theorem isProbDist_iidTripartite [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) (n : ℕ) :
    IsProbDist (iidTripartite P n) := by
  refine ⟨fun ⟨a, b, e⟩ => Finset.prod_nonneg fun i _ => hP.1 _, ?_⟩
  let e : (Fin n → α) × (Fin n → β) × (Fin n → γ) ≃ (Fin n → α × β × γ) :=
    { toFun := fun ⟨a, b, c⟩ i => (a i, b i, c i)
      invFun := fun f => (fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hsum : ∑ x, iidTripartite P n x = ∑ f : Fin n → α × β × γ, ∏ i, P (f i) :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, ← Fintype.prod_sum]
  simp [hP.2]

/-- Shannon entropy of a finite probability distribution is nonnegative. -/
@[category API, AMS 94]
theorem shannonEntropy_nonneg [Fintype α] {P : α → ℝ} (hP : IsProbDist P) :
    0 ≤ shannonEntropy P := by
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => Real.negMulLog_nonneg (hP.1 x) (hP.le_one x)
  · exact (Real.log_pos one_lt_two).le

/-- Shannon entropy is invariant under relabeling the alphabet by an equivalence. -/
@[category API, AMS 94]
theorem shannonEntropy_comp_equiv [Fintype α] [Fintype β] (e : α ≃ β) (P : β → ℝ) :
    shannonEntropy (P ∘ e) = shannonEntropy P := by
  unfold shannonEntropy
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The Shannon entropy of a uniform bit is `1`. -/
@[category test, AMS 94]
theorem shannonEntropy_uniform_two :
    shannonEntropy (fun _ : Fin 2 => (1 / 2 : ℝ)) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  simp only [shannonEntropy, Fin.sum_univ_two, Real.negMulLog, one_div, Real.log_inv]
  field_simp [hlog2]
  ring

/-- The Shannon entropy of a product distribution is the sum of the marginal entropies. -/
@[category API, AMS 94]
theorem shannonEntropy_prod [Fintype α] [Fintype β] {P : α → ℝ} {Q : β → ℝ}
    (hP : IsProbDist P) (hQ : IsProbDist Q) :
    shannonEntropy (fun p : α × β => P p.1 * Q p.2) = shannonEntropy P + shannonEntropy Q := by
  unfold shannonEntropy
  rw [← add_div]
  congr 1
  simp only [Fintype.sum_prod_type, Real.negMulLog_mul, Finset.sum_add_distrib]
  have h1 : ∑ a : α, ∑ b : β, Q b * Real.negMulLog (P a) = ∑ a : α, Real.negMulLog (P a) := by
    simp_rw [← Finset.sum_mul, hQ.2, one_mul]
  have h2 : ∑ a : α, ∑ b : β, P a * Real.negMulLog (Q b) = ∑ b : β, Real.negMulLog (Q b) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hP.2, one_mul]
  rw [h1, h2]

/-- Conditional mutual information $I(A : B \mid E)$ is nonnegative. -/
@[category API, AMS 94]
theorem condMutualInfo_nonneg [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    0 ≤ condMutualInfo P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold condMutualInfo shannonEntropy
  rw [← add_div, ← sub_div, ← sub_div]
  apply div_nonneg _ hlog2.le
  have hAE_nonneg : ∀ a e, 0 ≤ marginalAE P (a, e) := fun a e =>
    Finset.sum_nonneg fun b _ => hP.1 (a, b, e)
  have hBE_nonneg : ∀ b e, 0 ≤ marginalBE P (b, e) := fun b e =>
    Finset.sum_nonneg fun a _ => hP.1 (a, b, e)
  have hE_nonneg : ∀ e, 0 ≤ marginalE P e := fun e =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hP.1 (a, b, e)
  have hsum_AE : ∑ p : α × γ, Real.negMulLog (marginalAE P p) =
      ∑ a : α, ∑ b : β, ∑ e : γ, -P (a, b, e) * Real.log (marginalAE P (a, e)) := by
    simp only [Fintype.sum_prod_type, Real.negMulLog, marginalAE, neg_mul, Finset.sum_mul,
      Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have hsum_BE : ∑ p : β × γ, Real.negMulLog (marginalBE P p) =
      ∑ a : α, ∑ b : β, ∑ e : γ, -P (a, b, e) * Real.log (marginalBE P (b, e)) := by
    simp only [Fintype.sum_prod_type, Real.negMulLog, marginalBE, neg_mul, Finset.sum_mul,
      Finset.sum_neg_distrib]
    congr 1
    calc ∑ b : β, ∑ e : γ, ∑ a : α, P (a, b, e) * Real.log (∑ a', P (a', b, e))
        = ∑ b : β, ∑ a : α, ∑ e : γ, P (a, b, e) * Real.log (∑ a', P (a', b, e)) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a : α, ∑ b : β, ∑ e : γ, P (a, b, e) * Real.log (∑ a', P (a', b, e)) :=
            Finset.sum_comm
  have hsum_P : ∑ x : α × β × γ, Real.negMulLog (P x) =
      ∑ a : α, ∑ b : β, ∑ e : γ, -P (a, b, e) * Real.log (P (a, b, e)) := by
    simp [Fintype.sum_prod_type, Real.negMulLog]
  have hsum_E : ∑ e : γ, Real.negMulLog (marginalE P e) =
      ∑ a : α, ∑ b : β, ∑ e : γ, -P (a, b, e) * Real.log (marginalE P e) := by
    simp only [Real.negMulLog, marginalE, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hsum_AE, hsum_BE, hsum_P, hsum_E]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  let g : α → β → γ → ℝ := fun a b e =>
    if marginalE P e = 0 then 0 else marginalAE P (a, e) * marginalBE P (b, e) / marginalE P e
  have hpoint : ∀ a b e, P (a, b, e) - g a b e ≤
      -P (a, b, e) * Real.log (marginalAE P (a, e)) +
      -P (a, b, e) * Real.log (marginalBE P (b, e)) -
      -P (a, b, e) * Real.log (P (a, b, e)) -
      -P (a, b, e) * Real.log (marginalE P e) := by
    intro a b e
    rcases eq_or_lt_of_le (hP.1 (a, b, e)) with hp0 | hp
    · rw [← hp0]
      simp only [neg_zero, zero_mul, add_zero, sub_zero, zero_sub, neg_nonpos]
      dsimp only [g]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hAE_nonneg a e) (hBE_nonneg b e)) (hE_nonneg e)
    · have hAE_pos : 0 < marginalAE P (a, e) :=
        lt_of_lt_of_le hp (Finset.single_le_sum (fun b' _ => hP.1 (a, b', e)) (Finset.mem_univ b))
      have hBE_pos : 0 < marginalBE P (b, e) :=
        lt_of_lt_of_le hp (Finset.single_le_sum (fun a' _ => hP.1 (a', b, e)) (Finset.mem_univ a))
      have hE_pos : 0 < marginalE P e :=
        lt_of_lt_of_le hAE_pos
          (Finset.single_le_sum (fun a' _ => hAE_nonneg a' e) (Finset.mem_univ a))
      have hratio_pos :
          0 < marginalAE P (a, e) * marginalBE P (b, e) / (P (a, b, e) * marginalE P e) :=
        div_pos (mul_pos hAE_pos hBE_pos) (mul_pos hp hE_pos)
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div (mul_pos hAE_pos hBE_pos).ne' (mul_pos hp hE_pos).ne',
        Real.log_mul hAE_pos.ne' hBE_pos.ne', Real.log_mul hp.ne' hE_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      have hsimp : P (a, b, e) * (marginalAE P (a, e) * marginalBE P (b, e) /
          (P (a, b, e) * marginalE P e) - 1) =
          marginalAE P (a, e) * marginalBE P (b, e) / marginalE P e - P (a, b, e) := by
        field_simp [hp.ne', hE_pos.ne']
      rw [hsimp] at hmul
      dsimp only [g]
      rw [ite_eq_right hE_pos.ne']
      linarith
  have hsum_le : ∑ a : α, ∑ b : β, ∑ e : γ, (P (a, b, e) - g a b e) ≤
      ∑ a : α, ∑ b : β, ∑ e : γ,
        (-P (a, b, e) * Real.log (marginalAE P (a, e)) +
         -P (a, b, e) * Real.log (marginalBE P (b, e)) -
         -P (a, b, e) * Real.log (P (a, b, e)) -
         -P (a, b, e) * Real.log (marginalE P e)) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun e _ =>
      hpoint a b e
  refine le_trans ?_ hsum_le
  simp only [Finset.sum_sub_distrib]
  have hPsum : ∑ a : α, ∑ b : β, ∑ e : γ, P (a, b, e) = 1 := by
    simpa [Fintype.sum_prod_type] using hP.2
  have hgsum : ∑ a : α, ∑ b : β, ∑ e : γ, g a b e = 1 := by
    have hswap : ∑ a : α, ∑ b : β, ∑ e : γ, g a b e = ∑ e : γ, ∑ a : α, ∑ b : β, g a b e := by
      calc ∑ a : α, ∑ b : β, ∑ e : γ, g a b e
          = ∑ a : α, ∑ e : γ, ∑ b : β, g a b e := by
              congr 1; ext a; exact Finset.sum_comm
        _ = ∑ e : γ, ∑ a : α, ∑ b : β, g a b e := Finset.sum_comm
    rw [hswap]
    have heach : ∀ e : γ, ∑ a : α, ∑ b : β, g a b e = marginalE P e := by
      intro e
      dsimp only [g]
      by_cases he : marginalE P e = 0
      · simp [he]
      · simp only [ite_eq_right he]
        have hA : ∑ a : α, marginalAE P (a, e) = marginalE P e := rfl
        have hB : ∑ b : β, marginalBE P (b, e) = marginalE P e := by
          simp only [marginalBE, marginalE]
          exact Finset.sum_comm
        calc ∑ a : α, ∑ b : β, marginalAE P (a, e) * marginalBE P (b, e) / marginalE P e
            = ∑ a : α, (marginalAE P (a, e) * ∑ b : β, marginalBE P (b, e)) / marginalE P e := by
                congr 1; ext a; rw [← Finset.sum_div, ← Finset.mul_sum]
          _ = (∑ a : α, marginalAE P (a, e)) * (∑ b : β, marginalBE P (b, e)) / marginalE P e := by
                rw [← Finset.sum_div, ← Finset.sum_mul]
          _ = marginalE P e * marginalE P e / marginalE P e := by rw [hA, hB]
          _ = marginalE P e := mul_div_cancel_right₀ _ he
    simp_rw [heach]
    have hEsum : ∑ e : γ, marginalE P e = ∑ a : α, ∑ b : β, ∑ e : γ, P (a, b, e) := by
      simp only [marginalE]
      rw [Finset.sum_comm]
      congr 1; ext a; exact Finset.sum_comm
    rw [hEsum, hPsum]
  rw [hPsum, hgsum, sub_self]

/-- The intrinsic conditional mutual information $I(A : B \downarrow E)$ is nonnegative. -/
@[category API, AMS 94]
theorem intrinsicInfo_nonneg [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    0 ≤ intrinsicInfo P := by
  apply Real.sInf_nonneg
  rintro v ⟨m, W, hW, rfl⟩
  exact condMutualInfo_nonneg (isProbDist_applyChannelE hP hW)

/-- $I(A : B \downarrow E) \le I(A : B \mid \bar{E})$ for every finite stochastic channel
$W : \gamma \to \operatorname{Fin} m$. -/
@[category API, AMS 94]
theorem intrinsicInfo_le_applyChannelE [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) {m : ℕ} {W : γ → Fin m → ℝ} (hW : IsChannel W) :
    intrinsicInfo P ≤ condMutualInfo (applyChannelE P W) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨k, W', hW', rfl⟩
    exact condMutualInfo_nonneg (isProbDist_applyChannelE hP hW')
  · exact ⟨m, W, hW, rfl⟩

/-- The intrinsic conditional mutual information is bounded above by the conditional mutual
information: $I(A : B \downarrow E) \le I(A : B \mid E)$. -/
@[category API, AMS 94]
theorem intrinsicInfo_le_condMutualInfo [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    intrinsicInfo P ≤ condMutualInfo P := by
  let e : γ ≃ Fin (Fintype.card γ) := Fintype.equivFin γ
  let W : γ → Fin (Fintype.card γ) → ℝ := fun g g' => if e g = g' then 1 else 0
  have hW : IsChannel W := by
    refine ⟨fun g g' => by dsimp [W]; split_ifs <;> norm_num, fun g => ?_⟩
    simp [W]
  have happly : ∀ a b g', applyChannelE P W (a, b, g') = P (a, b, e.symm g') := by
    intro a b g'
    simp only [applyChannelE, W, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (e.symm g')]
    · simp
    · intro g _ hne
      rw [ite_eq_right]
      intro heq
      exact hne (e.injective (by simpa using heq))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hEq : condMutualInfo (applyChannelE P W) = condMutualInfo P := by
    unfold condMutualInfo
    have h1 : shannonEntropy (marginalAE (applyChannelE P W)) = shannonEntropy (marginalAE P) := by
      have : marginalAE (applyChannelE P W) =
          marginalAE P ∘ Equiv.prodCongr (Equiv.refl α) e.symm := by
        ext ⟨a, g'⟩; simp [marginalAE, happly]
      rw [this, shannonEntropy_comp_equiv]
    have h2 : shannonEntropy (marginalBE (applyChannelE P W)) = shannonEntropy (marginalBE P) := by
      have : marginalBE (applyChannelE P W) =
          marginalBE P ∘ Equiv.prodCongr (Equiv.refl β) e.symm := by
        ext ⟨b, g'⟩; simp [marginalBE, happly]
      rw [this, shannonEntropy_comp_equiv]
    have h3 : shannonEntropy (applyChannelE P W) = shannonEntropy P := by
      have : applyChannelE P W = P ∘ Equiv.prodCongr (Equiv.refl α)
          (Equiv.prodCongr (Equiv.refl β) e.symm) := by
        ext ⟨a, b, g'⟩; simp [happly]
      rw [this, shannonEntropy_comp_equiv]
    have h4 : shannonEntropy (marginalE (applyChannelE P W)) = shannonEntropy (marginalE P) := by
      have : marginalE (applyChannelE P W) = marginalE P ∘ e.symm := by
        ext g'; simp [marginalE, happly]
      rw [this, shannonEntropy_comp_equiv]
    rw [h1, h2, h3, h4]
  rw [← hEq]
  exact intrinsicInfo_le_applyChannelE hP hW

/-- A product distribution $P_A \otimes P_B \otimes P_E$ has zero conditional mutual information. -/
@[category API, AMS 94]
theorem condMutualInfo_prod [Fintype α] [Fintype β] [Fintype γ]
    {PA : α → ℝ} {PB : β → ℝ} {PE : γ → ℝ}
    (hA : IsProbDist PA) (hB : IsProbDist PB) (hE : IsProbDist PE) :
    condMutualInfo (fun x : α × β × γ => PA x.1 * PB x.2.1 * PE x.2.2) = 0 := by
  let P : α × β × γ → ℝ := fun x => PA x.1 * PB x.2.1 * PE x.2.2
  have hAE : marginalAE P = fun p : α × γ => PA p.1 * PE p.2 := by
    ext ⟨a, e⟩
    simp only [marginalAE, P]
    calc ∑ b : β, PA a * PB b * PE e
        = (PA a * PE e) * ∑ b : β, PB b := by
            rw [Finset.mul_sum]; congr 1; ext b; ring
      _ = PA a * PE e := by rw [hB.2, mul_one]
  have hBE : marginalBE P = fun p : β × γ => PB p.1 * PE p.2 := by
    ext ⟨b, e⟩
    simp only [marginalBE, P]
    calc ∑ a : α, PA a * PB b * PE e
        = (PB b * PE e) * ∑ a : α, PA a := by
            rw [Finset.mul_sum]; congr 1; ext a; ring
      _ = PB b * PE e := by rw [hA.2, mul_one]
  have hE' : marginalE P = PE := by
    ext e
    simp only [marginalE, P]
    calc ∑ a : α, ∑ b : β, PA a * PB b * PE e
        = ∑ a : α, (PA a * PE e) * ∑ b : β, PB b := by
            congr 1; ext a; rw [Finset.mul_sum]; congr 1; ext b; ring
      _ = (∑ a : α, PA a) * PE e := by simp_rw [hB.2, mul_one, ← Finset.sum_mul]
      _ = PE e := by rw [hA.2, one_mul]
  have hBE_dist : IsProbDist (fun p : β × γ => PB p.1 * PE p.2) := by
    refine ⟨fun p => mul_nonneg (hB.1 _) (hE.1 _), ?_⟩
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, hE.2, hB.2]
  have hP_ent : shannonEntropy P = shannonEntropy PA + (shannonEntropy PB + shannonEntropy PE) := by
    have hP_eq : P = fun x : α × (β × γ) => PA x.1 * (PB x.2.1 * PE x.2.2) := by
      ext ⟨a, b, e⟩; dsimp [P]; ring
    rw [hP_eq, shannonEntropy_prod hA hBE_dist, shannonEntropy_prod hB hE]
  change shannonEntropy (marginalAE P) + shannonEntropy (marginalBE P) -
    shannonEntropy P - shannonEntropy (marginalE P) = 0
  rw [hAE, hBE, hE', shannonEntropy_prod hA hE, shannonEntropy_prod hB hE, hP_ent]
  ring

/-- A product distribution $P_A \otimes P_B \otimes P_E$ has zero intrinsic conditional mutual
information. -/
@[category test, AMS 94]
theorem intrinsicInfo_prod [Fintype α] [Fintype β] [Fintype γ]
    {PA : α → ℝ} {PB : β → ℝ} {PE : γ → ℝ}
    (hA : IsProbDist PA) (hB : IsProbDist PB) (hE : IsProbDist PE) :
    intrinsicInfo (fun x : α × β × γ => PA x.1 * PB x.2.1 * PE x.2.2) = 0 := by
  have hP : IsProbDist (fun x : α × β × γ => PA x.1 * PB x.2.1 * PE x.2.2) := by
    refine ⟨fun x => mul_nonneg (mul_nonneg (hA.1 _) (hB.1 _)) (hE.1 _), ?_⟩
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hE.2, mul_one, hB.2, hA.2]
  apply le_antisymm
  · calc intrinsicInfo (fun x : α × β × γ => PA x.1 * PB x.2.1 * PE x.2.2)
        ≤ condMutualInfo (fun x : α × β × γ => PA x.1 * PB x.2.1 * PE x.2.2) :=
          intrinsicInfo_le_condMutualInfo hP
      _ = 0 := condMutualInfo_prod hA hB hE
  · exact intrinsicInfo_nonneg hP

/-- The reduced intrinsic information $I(A : B \downarrow\downarrow E)$ is nonnegative. -/
@[category API, AMS 94]
theorem reducedIntrinsicInfo_nonneg [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    0 ≤ reducedIntrinsicInfo P := by
  apply Real.sInf_nonneg
  rintro v ⟨m, U, hU, rfl⟩
  exact add_nonneg (intrinsicInfo_nonneg (isProbDist_extendE hP hU))
    (shannonEntropy_nonneg (isProbDist_channelOutputDist hP hU))

/-- The reduced intrinsic information is bounded above by the intrinsic information:
$I(A : B \downarrow\downarrow E) \le I(A : B \downarrow E)$ [RW03]. -/
@[category API, AMS 94]
theorem reducedIntrinsicInfo_le_intrinsicInfo [Fintype α] [Fintype β] [Fintype γ]
    {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    reducedIntrinsicInfo P ≤ intrinsicInfo P := by
  let U : α × β × γ → Fin 1 → ℝ := fun _ _ => 1
  have hU : IsChannel U := ⟨fun _ _ => zero_le_one, fun _ => by simp [U]⟩
  have hH : shannonEntropy (channelOutputDist P U) = 0 := by
    simp [shannonEntropy, channelOutputDist, U, hP.2]
  have hI : intrinsicInfo (extendE P U) = intrinsicInfo P := by
    unfold intrinsicInfo
    congr 1
    ext v
    constructor
    · rintro ⟨m, W, hW, rfl⟩
      refine ⟨m, fun e e' => W (e, 0) e', ⟨fun e e' => hW.1 _ _, fun e => hW.2 _⟩, ?_⟩
      congr 1
      ext ⟨a, b, e'⟩
      simp [applyChannelE, extendE, U, Fintype.sum_prod_type]
    · rintro ⟨m, W, hW, rfl⟩
      refine ⟨m, fun eu e' => W eu.1 e', ⟨fun eu e' => hW.1 _ _, fun eu => hW.2 _⟩, ?_⟩
      congr 1
      ext ⟨a, b, e'⟩
      simp [applyChannelE, extendE, U, Fintype.sum_prod_type]
  have hbdd : BddBelow {v : ℝ | ∃ (m : ℕ) (U' : α × β × γ → Fin m → ℝ),
      IsChannel U' ∧
        v = intrinsicInfo (extendE P U') + shannonEntropy (channelOutputDist P U')} := by
    refine ⟨0, ?_⟩
    rintro v ⟨m, U', hU', rfl⟩
    exact add_nonneg (intrinsicInfo_nonneg (isProbDist_extendE hP hU'))
      (shannonEntropy_nonneg (isProbDist_channelOutputDist hP hU'))
  calc reducedIntrinsicInfo P
      ≤ intrinsicInfo (extendE P U) + shannonEntropy (channelOutputDist P U) :=
        csInf_le hbdd ⟨1, U, hU, rfl⟩
    _ = intrinsicInfo P := by rw [hI, hH, add_zero]

end InformationTheory

section LOPC

/-- A finite-round interactive bipartite protocol using local operations and authenticated public
communication (LOPC). Alice and Bob independently sample finite private local randomness from
`QA` and `QB`, exchange `r` alternating public messages over `Fin m` (Alice on even rounds, Bob on
odd rounds), and compute local outputs in `α_out` and `β_out`. -/
structure LOPCProtocol (α β α_out β_out : Type*) where
  /-- Number of public communication rounds. -/
  r : ℕ
  /-- Size of the public message alphabet. -/
  m : ℕ
  /-- Size of Alice's private local randomness alphabet. -/
  dA : ℕ
  /-- Size of Bob's private local randomness alphabet. -/
  dB : ℕ
  /-- Distribution of Alice's private local randomness. -/
  QA : Fin dA → ℝ
  /-- Distribution of Bob's private local randomness. -/
  QB : Fin dB → ℝ
  /-- `QA` is a valid probability distribution. -/
  hQA : IsProbDist QA
  /-- `QB` is a valid probability distribution. -/
  hQB : IsProbDist QB
  /-- Alice's message function for even rounds. -/
  sendA : (t : Fin r) → α → Fin dA → (Fin t → Fin m) → Fin m
  /-- Bob's message function for odd rounds. -/
  sendB : (t : Fin r) → β → Fin dB → (Fin t → Fin m) → Fin m
  /-- Alice's final output function. -/
  outA : α → Fin dA → (Fin r → Fin m) → α_out
  /-- Bob's final output function. -/
  outB : β → Fin dB → (Fin r → Fin m) → β_out

/-- Prefix of the public transcript generated during the first `k` rounds of an LOPC protocol. -/
def LOPCProtocol.runTranscript {α β α_out β_out : Type*}
    (proto : LOPCProtocol α β α_out β_out) :
    (k : ℕ) → k ≤ proto.r → α → Fin proto.dA → β → Fin proto.dB → (Fin k → Fin proto.m)
  | 0, _, _, _, _, _ => Fin.elim0
  | k + 1, hk, a, rA, b, rB =>
      let prev := proto.runTranscript k (Nat.le_of_succ_le hk) a rA b rB
      let nextMsg :=
        if k % 2 = 0 then proto.sendA ⟨k, hk⟩ a rA prev
        else proto.sendB ⟨k, hk⟩ b rB prev
      Fin.snoc prev nextMsg

/-- Full public communication transcript produced by an LOPC protocol. -/
def LOPCProtocol.transcript {α β α_out β_out : Type*}
    (proto : LOPCProtocol α β α_out β_out)
    (a : α) (rA : Fin proto.dA) (b : β) (rB : Fin proto.dB) : Fin proto.r → Fin proto.m :=
  proto.runTranscript proto.r le_rfl a rA b rB

/-- Joint distribution of `(outA, outB, (E, transcript))` produced when an LOPC protocol is run on
an initial tripartite distribution $P_{ABE}$. -/
def LOPCProtocol.outputDist {α β γ α_out β_out : Type*}
    [Fintype α] [Fintype β] [DecidableEq α_out] [DecidableEq β_out]
    (proto : LOPCProtocol α β α_out β_out) (P : α × β × γ → ℝ) :
    α_out × β_out × (γ × (Fin proto.r → Fin proto.m)) → ℝ :=
  fun (x, y, e, c) =>
    ∑ a : α, ∑ b : β, ∑ rA : Fin proto.dA, ∑ rB : Fin proto.dB,
      if proto.outA a rA (proto.transcript a rA b rB) = x ∧
         proto.outB b rB (proto.transcript a rA b rB) = y ∧
         proto.transcript a rA b rB = c
      then P (a, b, e) * proto.QA rA * proto.QB rB
      else 0

/-- Joint distribution of `(outA, outB, transcript)` produced when an LOPC protocol is run on an
initial bipartite distribution $P_{AB}$ with no prior eavesdropper register (used for formation). -/
def LOPCProtocol.outputDistNoEve {α β α_out β_out : Type*}
    [Fintype α] [Fintype β] [DecidableEq α_out] [DecidableEq β_out]
    (proto : LOPCProtocol α β α_out β_out) (P : α × β → ℝ) :
    α_out × β_out × (Fin proto.r → Fin proto.m) → ℝ :=
  fun (x, y, c) =>
    ∑ a : α, ∑ b : β, ∑ rA : Fin proto.dA, ∑ rB : Fin proto.dB,
      if proto.outA a rA (proto.transcript a rA b rB) = x ∧
         proto.outB b rB (proto.transcript a rA b rB) = y ∧
         proto.transcript a rA b rB = c
      then P (a, b) * proto.QA rA * proto.QB rB
      else 0

/-- Executing an LOPC protocol on a valid joint distribution produces a valid joint distribution. -/
@[category API, AMS 60 94]
theorem LOPCProtocol.isProbDist_outputDist {α β γ α_out β_out : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α_out] [Fintype β_out]
    [DecidableEq α_out] [DecidableEq β_out]
    (proto : LOPCProtocol α β α_out β_out) {P : α × β × γ → ℝ} (hP : IsProbDist P) :
    IsProbDist (proto.outputDist P) := by
  refine ⟨fun ⟨x, y, e, c⟩ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun rA _ => Finset.sum_nonneg fun rB _ => ?_, ?_⟩
  · split_ifs
    · exact mul_nonneg (mul_nonneg (hP.1 _) (proto.hQA.1 rA)) (proto.hQB.1 rB)
    · exact le_rfl
  · simp only [LOPCProtocol.outputDist, Fintype.sum_prod_type]
    have hinner : ∀ (e : γ) (a : α) (b : β) (rA : Fin proto.dA) (rB : Fin proto.dB),
        ∑ x : α_out, ∑ y : β_out, ∑ c : Fin proto.r → Fin proto.m,
          (if proto.outA a rA (proto.transcript a rA b rB) = x ∧
              proto.outB b rB (proto.transcript a rA b rB) = y ∧
              proto.transcript a rA b rB = c
           then P (a, b, e) * proto.QA rA * proto.QB rB
           else 0) =
        P (a, b, e) * proto.QA rA * proto.QB rB := by
      intro e a b rA rB
      rw [Finset.sum_eq_single (proto.outA a rA (proto.transcript a rA b rB))]
      · rw [Finset.sum_eq_single (proto.outB b rB (proto.transcript a rA b rB))]
        · rw [Finset.sum_eq_single (proto.transcript a rA b rB)]
          · simp
          · intro c _ hc; exact ite_eq_right (fun h => hc h.2.2.symm)
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          exact Finset.sum_eq_zero fun c _ => ite_eq_right (fun h => hy h.2.1.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c _ =>
          ite_eq_right (fun h => hx h.1.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    let eSwap : (α_out × β_out × γ × (Fin proto.r → Fin proto.m)) ×
          (α × β × Fin proto.dA × Fin proto.dB) ≃
        (γ × α × β × Fin proto.dA × Fin proto.dB) ×
          (α_out × β_out × (Fin proto.r → Fin proto.m)) :=
      { toFun := fun ⟨⟨x, y, e, c⟩, ⟨a, b, rA, rB⟩⟩ => ⟨⟨e, a, b, rA, rB⟩, ⟨x, y, c⟩⟩
        invFun := fun ⟨⟨e, a, b, rA, rB⟩, ⟨x, y, c⟩⟩ => ⟨⟨x, y, e, c⟩, ⟨a, b, rA, rB⟩⟩
        left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _, _, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
    let term : (γ × α × β × Fin proto.dA × Fin proto.dB) ×
          (α_out × β_out × (Fin proto.r → Fin proto.m)) → ℝ :=
      fun ⟨⟨e, a, b, rA, rB⟩, ⟨x, y, c⟩⟩ =>
        if proto.outA a rA (proto.transcript a rA b rB) = x ∧
           proto.outB b rB (proto.transcript a rA b rB) = y ∧
           proto.transcript a rA b rB = c
        then P (a, b, e) * proto.QA rA * proto.QB rB
        else 0
    have hswap :
        ∑ x : α_out, ∑ y : β_out, ∑ e : γ, ∑ c : Fin proto.r → Fin proto.m,
          ∑ a : α, ∑ b : β, ∑ rA : Fin proto.dA, ∑ rB : Fin proto.dB,
            term ((e, a, b, rA, rB), (x, y, c)) =
        ∑ e : γ, ∑ a : α, ∑ b : β, ∑ rA : Fin proto.dA, ∑ rB : Fin proto.dB,
          ∑ x : α_out, ∑ y : β_out, ∑ c : Fin proto.r → Fin proto.m,
            term ((e, a, b, rA, rB), (x, y, c)) := by
      have h1 : ∑ p, term (eSwap p) = ∑ q, term q := Fintype.sum_equiv eSwap _ _ fun _ => rfl
      simp only [Fintype.sum_prod_type] at h1
      exact h1
    change ∑ x : α_out, ∑ y : β_out, ∑ e : γ, ∑ c : Fin proto.r → Fin proto.m,
        ∑ a : α, ∑ b : β, ∑ rA : Fin proto.dA, ∑ rB : Fin proto.dB,
          term ((e, a, b, rA, rB), (x, y, c)) = 1
    rw [hswap]
    simp_rw [term, hinner]
    simp_rw [← Finset.mul_sum, proto.hQB.2, mul_one]
    simp_rw [← Finset.mul_sum, proto.hQA.2, mul_one]
    have hPe : ∑ e : γ, ∑ a : α, ∑ b : β, P (a, b, e) = ∑ a : α, ∑ b : β, ∑ e : γ, P (a, b, e) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hPe]
    simpa [Fintype.sum_prod_type] using hP.2

/-- The ideal shared secret key distribution on `Fin M × Fin M × Z` with the same eavesdropper
marginal as `Q`: $K_A = K_B$ is uniform on `Fin M` and independent of $Z$. -/
def idealKeyDist {Z : Type*} [Fintype Z] (M : ℕ) (Q : Fin M × Fin M × Z → ℝ) :
    Fin M × Fin M × Z → ℝ :=
  fun (kA, kB, z) => if kA = kB then (1 / (M : ℝ)) * marginalE Q z else 0

/-- A nonnegative rate $R$ is achievable for secret-key agreement from $P_{ABE}$ [Ma93, RW03] if for
every $\varepsilon > 0$ and all sufficiently large $n \ge 1$, there exists an LOPC protocol on $n$
i.i.d. copies of $P$ outputting keys in $\operatorname{Fin} M$ with
$\frac{\log_2 M}{n} \ge R - \varepsilon$ whose joint distribution with Eve's total view $(E^n, C)$
is within total variation distance $\varepsilon$ of an ideal uniform secret key. -/
def IsAchievableSecretKeyRate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α × β × γ → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n ≥ N₀,
    ∃ (M : ℕ) (_ : 1 ≤ M)
      (proto : LOPCProtocol (Fin n → α) (Fin n → β) (Fin M) (Fin M)),
      R - ε ≤ Real.log (M : ℝ) / ((n : ℝ) * Real.log 2) ∧
      tvDist (proto.outputDist (iidTripartite P n))
        (idealKeyDist M (proto.outputDist (iidTripartite P n))) ≤ ε

/-- The secret key rate $S(A : B \| E)$ of a finite tripartite distribution $P_{ABE}$ [Ma93]. -/
def secretKeyRate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α × β × γ → ℝ) : ℝ :=
  sSup {R : ℝ | IsAchievableSecretKeyRate P R}

/-- Uniform shared secret key on `Fin M × Fin M` with $K_A = K_B$. -/
def sharedSecretKeyDist (M : ℕ) : Fin M × Fin M → ℝ :=
  fun (kA, kB) => if kA = kB then 1 / (M : ℝ) else 0

/-- A nonnegative rate $R$ is achievable for forming $P_{ABE}$ [RW03, Definition 5] if for every
$\varepsilon > 0$ and all sufficiently large $n$, starting from $\lfloor R n \rfloor$ shared uniform
secret key bits, Alice and Bob can execute an LOPC protocol outputting $(A'^n, B'^n)$ with public
transcript $C$ such that $(A'^n, B'^n, C)$ is within total variation distance $\varepsilon$ of
$(A^n, B^n, W(E^n))$ for some stochastic channel $W : \gamma^n \to \mathcal{C}$. -/
def IsAchievableFormationRate {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] (P : α × β × γ → ℝ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ (proto : LOPCProtocol (Fin (2 ^ Nat.floor (R * n))) (Fin (2 ^ Nat.floor (R * n)))
          (Fin n → α) (Fin n → β))
      (W : (Fin n → γ) → (Fin proto.r → Fin proto.m) → ℝ),
      IsChannel W ∧
      tvDist (proto.outputDistNoEve (sharedSecretKeyDist (2 ^ Nat.floor (R * n))))
        (applyChannelE (iidTripartite P n) W) ≤ ε

/-- The information of formation (secret key cost) $I_{\mathrm{form}}(A : B \mid E)$ [RW03]. -/
def infoOfFormation {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] (P : α × β × γ → ℝ) : ℝ :=
  sInf {R : ℝ | IsAchievableFormationRate P R}

/-- Rate `0` is always achievable for secret-key agreement (via the trivial zero-round protocol
outputting a constant key in `Fin 1`). -/
@[category test, AMS 94]
theorem isAchievableSecretKeyRate_zero {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α × β × γ → ℝ) : IsAchievableSecretKeyRate P 0 := by
  refine ⟨le_rfl, fun ε hε => ⟨1, le_rfl, fun n _ => ?_⟩⟩
  let proto : LOPCProtocol (Fin n → α) (Fin n → β) (Fin 1) (Fin 1) :=
    { r := 0
      m := 1
      dA := 1
      dB := 1
      QA := fun _ => 1
      QB := fun _ => 1
      hQA := ⟨fun _ => zero_le_one, by simp⟩
      hQB := ⟨fun _ => zero_le_one, by simp⟩
      sendA := fun t => Fin.elim0 t
      sendB := fun t => Fin.elim0 t
      outA := fun _ _ _ => 0
      outB := fun _ _ _ => 0 }
  refine ⟨1, le_rfl, proto, ?_, ?_⟩
  · simp only [Nat.cast_one, Real.log_one, zero_div]
    linarith
  · have hEq : idealKeyDist 1 (proto.outputDist (iidTripartite P n)) =
        proto.outputDist (iidTripartite P n) := by
      ext ⟨kA, kB, z⟩
      have hkA : kA = 0 := Subsingleton.elim _ _
      have hkB : kB = 0 := Subsingleton.elim _ _
      subst hkA; subst hkB
      simp [idealKeyDist, marginalE]
    rw [hEq]
    simp [tvDist, hε.le]

/-- The secret key rate $S(A : B \| E)$ is always nonnegative. -/
@[category API, AMS 94]
theorem secretKeyRate_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : α × β × γ → ℝ) : 0 ≤ secretKeyRate P :=
  Real.sSup_nonneg fun _ hR => hR.1

/-- The information of formation $I_{\mathrm{form}}(A : B \mid E)$ is always nonnegative. -/
@[category API, AMS 94]
theorem infoOfFormation_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] (P : α × β × γ → ℝ) : 0 ≤ infoOfFormation P :=
  Real.sInf_nonneg fun _ hR => hR.1

end LOPC

section TripartiteExample

/-- The tripartite probability distribution $P_1(A, B, C, E)$ of Acín, Cirac, and Masanes [ACM04],
uniform with weight $1/6$ on the six tuples $(0,0,0,0)$, $(0,0,1,1)$, $(0,1,0,2)$, $(1,0,1,3)$,
$(1,1,0,4)$, and $(1,1,1,0)$ in $\{0,1\}^3 \times \{0,1,2,3,4\}$. -/
def acmDistribution : Fin 2 × Fin 2 × Fin 2 × Fin 5 → ℝ
  | (0, 0, 0, 0) => 1 / 6
  | (0, 0, 1, 1) => 1 / 6
  | (0, 1, 0, 2) => 1 / 6
  | (1, 0, 1, 3) => 1 / 6
  | (1, 1, 0, 4) => 1 / 6
  | (1, 1, 1, 0) => 1 / 6
  | _ => 0

/-- Grouping $(AB) : C \mid E$ of a four-party distribution $P(A, B, C, E)$. -/
def splitAB_C {α β δ γ : Type*} (P : α × β × δ × γ → ℝ) : (α × β) × δ × γ → ℝ :=
  fun ((a, b), c, e) => P (a, b, c, e)

/-- Grouping $(AC) : B \mid E$ of a four-party distribution $P(A, B, C, E)$. -/
def splitAC_B {α β δ γ : Type*} (P : α × β × δ × γ → ℝ) : (α × δ) × β × γ → ℝ :=
  fun ((a, c), b, e) => P (a, b, c, e)

/-- Grouping $A : (BC) \mid E$ of a four-party distribution $P(A, B, C, E)$. -/
def splitA_BC {α β δ γ : Type*} (P : α × β × δ × γ → ℝ) : α × (β × δ) × γ → ℝ :=
  fun (a, (b, c), e) => P (a, b, c, e)

/-- The Acín–Cirac–Masanes distribution $P_1$ is a valid probability distribution. -/
@[category test, AMS 60 94]
theorem isProbDist_acmDistribution : IsProbDist acmDistribution := by
  constructor
  · rintro ⟨a, b, c, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> norm_num [acmDistribution]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_five, acmDistribution]
    norm_num

end TripartiteExample

section Conjectures

/--
**Open Quantum Problem 47: Is there bound information?**
Does there exist a finite bipartite joint probability distribution $P_{ABE}$ whose distillable
secret key rate is zero ($S(A : B \| E) = 0$) yet whose information of formation (secret key cost)
is strictly positive ($I_{\mathrm{form}}(A : B \mid E) > 0$)?

See [GW00, GRW02, RW03].
-/
@[category research open, question, AMS 81 94]
theorem bound_information :
    ∃ (a b e : ℕ) (P : Fin a × Fin b × Fin e → ℝ),
      IsProbDist P ∧ secretKeyRate P = 0 ∧ 0 < infoOfFormation P := by
  sorry

/--
**Open Quantum Problem 47 (intrinsic-information formulation [GW00]).**
Does there exist a finite bipartite joint probability distribution $P_{ABE}$ with zero secret key
rate ($S(A : B \| E) = 0$) and strictly positive intrinsic conditional mutual information
($I(A : B \downarrow E) > 0$)?

Since $I(A : B \downarrow E) \le I_{\mathrm{form}}(A : B \mid E)$ [RW03, Theorem 5], a positive
answer implies `bound_information`.
-/
@[category research open, question, AMS 81 94]
theorem bound_information.variants.intrinsic_info :
    ∃ (a b e : ℕ) (P : Fin a × Fin b × Fin e → ℝ),
      IsProbDist P ∧ secretKeyRate P = 0 ∧ 0 < intrinsicInfo P := by
  sorry

/--
Maurer–Wolf [MW99] and Renner–Wolf [RW03, Theorems 3 and 5]: for every finite distribution
$P_{ABE}$,
$$S(A : B \| E) \le I(A : B \downarrow\downarrow E) \le I(A : B \downarrow E)
  \le I_{\mathrm{form}}(A : B \mid E).$$
-/
@[category research solved, AMS 81 94]
theorem bound_information.variants.renner_wolf_bounds {a b e : ℕ}
    {P : Fin a × Fin b × Fin e → ℝ} (hP : IsProbDist P) :
    secretKeyRate P ≤ reducedIntrinsicInfo P ∧
    reducedIntrinsicInfo P ≤ intrinsicInfo P ∧
    intrinsicInfo P ≤ infoOfFormation P := by
  sorry

/--
Maurer–Wolf upper bound [MW99]: the secret key rate is bounded above by the intrinsic conditional
mutual information, $S(A : B \| E) \le I(A : B \downarrow E)$.
-/
@[category research solved, AMS 81 94]
theorem bound_information.variants.secretKeyRate_le_intrinsicInfo {a b e : ℕ}
    {P : Fin a × Fin b × Fin e → ℝ} (hP : IsProbDist P) :
    secretKeyRate P ≤ intrinsicInfo P :=
  (bound_information.variants.renner_wolf_bounds hP).1.trans
    (bound_information.variants.renner_wolf_bounds hP).2.1

/--
Renner–Wolf asymptotic bound information [RW03, Theorem 4]: although it remains open whether a
single bipartite distribution satisfies $S(A : B \| E) = 0 < I(A : B \downarrow E)$, there exist
distributions with arbitrarily small secret key rate and intrinsic information strictly exceeding
$1/2$.
-/
@[category research solved, AMS 81 94]
theorem bound_information.variants.asymptotic_gap :
    ∀ ε > 0, ∃ (a b e : ℕ) (P : Fin a × Fin b × Fin e → ℝ),
      IsProbDist P ∧ secretKeyRate P < ε ∧ 1 / 2 < intrinsicInfo P := by
  sorry

/--
Tripartite bound information [ACM04]: Acín, Cirac, and Masanes proved that multipartite bound
information exists. For their explicit tripartite distribution $P_1(A, B, C, E)$
(`acmDistribution`), the bipartitions $(AB) : C \mid E$ and $(AC) : B \mid E$ have zero intrinsic
information and zero secret key rate—preventing any pair of honest parties from distilling a secret
key even with the third party's assistance—whereas across the cut $A : (BC) \mid E$ the intrinsic
information and secret key rate both equal $1/3 > 0$, so $P_1$ cannot be formed by tripartite LOPC.
-/
@[category research solved, AMS 81 94]
theorem bound_information.variants.tripartite :
    intrinsicInfo (splitAB_C acmDistribution) = 0 ∧
    intrinsicInfo (splitAC_B acmDistribution) = 0 ∧
    secretKeyRate (splitAB_C acmDistribution) = 0 ∧
    secretKeyRate (splitAC_B acmDistribution) = 0 ∧
    intrinsicInfo (splitA_BC acmDistribution) = 1 / 3 ∧
    secretKeyRate (splitA_BC acmDistribution) = 1 / 3 := by
  sorry

end Conjectures

end

end OpenQuantumProblem47
