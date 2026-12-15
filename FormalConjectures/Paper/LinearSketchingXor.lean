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
# $\mathbb{F}_2$-Linear Sketching Optimality for Total Boolean XOR Functions

For a total Boolean function $f : \mathbb{F}_2^n \to \{0, 1\}$, let $f^\oplus(x, y) := f(x + y)$
be its XOR lift. A public-coin randomized $\mathbb{F}_2$-linear sketch of dimension $m$ with
error at most $1/3$ samples a random matrix $A \in \mathbb{F}_2^{m \times n}$ and a (possibly
nonlinear) decoder $g : \mathbb{F}_2^m \to \{0, 1\}$ from a finite probability distribution so
that $\Pr[g(A z) = f(z)] \ge 2/3$ for every $z \in \mathbb{F}_2^n$. By linearity,
$A(x + y) = A x + A y$, so every $m$-bit randomized $\mathbb{F}_2$-linear sketch for $f$ yields
an $m$-bit public-coin randomized one-way communication protocol for $f^\oplus$:
$$R^\to_{1/3}(f^\oplus) \le R^{\mathbb{F}_2}_{\mathrm{lin}, 1/3}(f).$$

In the streaming setting over $\mathbb{Z}$, Li, Nguyen, and Woodruff showed that space-efficient
turnstile streaming algorithms can be converted into linear sketches, and Hosseini, Lovett, and
Yaroslavtsev proved an analogous reduction over $\mathbb{F}_2$ for sufficiently long update
streams. For the one-shot two-party problem over $\mathbb{F}_2$, Kannan, Mossel, Sanyal, and
Yaroslavtsev studied $\mathbb{F}_2$-linear sketching extensively, and Yaroslavtsev posed
Open Problem 78 on the Sublinear Algorithms open problem list (`sublinear.info/78`, see also
Kannan–Mossel–Sanyal–Yaroslavtsev, CCC 2018, Conjecture 3): is
$R^{\mathbb{F}_2}_{\mathrm{lin}, 1/3}(f) = \tilde{\Theta}\bigl(R^\to_{1/3}(f^\oplus)\bigr)$,
i.e., are the two complexities equivalent up to polylogarithmic factors for every total Boolean
function $f : \mathbb{F}_2^n \to \{0, 1\}$?

*References:*

* G. Yaroslavtsev, [Open Problem 78: Linear sketching over $\mathbb{F}_2$](https://sublinear.info/index.php?title=Open_Problems:78),
  List of Open Problems in Sublinear Algorithms (2017).
* S. Kannan, E. Mossel, S. Sanyal, and G. Yaroslavtsev, [Linear sketching over $\mathbb{F}_2$](https://doi.org/10.4230/LIPIcs.CCC.2018.8),
  in 33rd Computational Complexity Conference (CCC 2018), LIPIcs, vol. 102, pp. 8:1–8:37
  (arXiv:1611.01879).
* Y. Li, H. L. Nguyen, and D. P. Woodruff, [Turnstile streaming algorithms might as well be linear sketches](https://doi.org/10.1145/2591796.2591812),
  in Proceedings of the 46th Annual ACM Symposium on Theory of Computing (STOC 2014),
  pp. 174–183.
* H. Hatami, K. Hosseini, and S. Lovett, [Structure of protocols for XOR functions](https://doi.org/10.1137/17M1136869),
  SIAM J. Comput. 47 (2018), no. 1, 208–217.
* K. Hosseini, S. Lovett, and G. Yaroslavtsev, [Optimality of linear sketching under modular updates](https://doi.org/10.4230/LIPIcs.CCC.2019.13),
  in 34th Computational Complexity Conference (CCC 2019), LIPIcs, vol. 137, pp. 13:1–13:17
  (arXiv:1809.09063).
* V. V. Podolskii and D. Sluch, [One-way communication complexity of partial XOR functions](https://doi.org/10.4230/LIPIcs.ICALP.2024.116),
  in 51st International Colloquium on Automata, Languages, and Programming (ICALP 2024),
  LIPIcs, vol. 297, pp. 116:1–116:16 (arXiv:2310.20606).
-/

@[expose] public section

open scoped Matrix

namespace LinearSketchingXor

/-- A public-coin randomized one-way communication protocol of message length $m$ bits for the
XOR function $f^\oplus(x, y) = f(x + y)$ on $\mathbb{F}_2^n$ with worst-case two-sided error at
most $1/3$. The public randomness is given by a finite probability distribution `prob` on
`Fin numCoins`; the condition `∑ ω, prob ω = 1` automatically ensures `0 < numCoins`. -/
structure OneWayXORProtocol {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (m : ℕ) where
  /-- Number of public-coin outcomes. -/
  numCoins : ℕ
  /-- Probability distribution over public-coin outcomes. -/
  prob : Fin numCoins → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  /-- Probabilities sum to $1$ (forcing `0 < numCoins`). -/
  prob_sum : ∑ ω, prob ω = 1
  /-- Alice's $m$-bit encoder. -/
  alice : Fin numCoins → (Fin n → ZMod 2) → (Fin m → ZMod 2)
  /-- Bob's decoder given the public coin, Alice's $m$-bit message, and his input $y$. -/
  bob : Fin numCoins → (Fin m → ZMod 2) → (Fin n → ZMod 2) → Bool
  /-- Worst-case success probability is at least $2/3$ on every input pair $(x, y)$. -/
  correct : ∀ x y : Fin n → ZMod 2,
    (2 / 3 : ℝ) ≤ ∑ ω, if bob ω (alice ω x) y = f (x + y) then prob ω else 0

/-- There exists a public-coin randomized one-way protocol of message length $m$ bits for
$f^\oplus$ with worst-case error at most $1/3$. -/
def HasOneWayXORProtocol {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (m : ℕ) : Prop :=
  Nonempty (OneWayXORProtocol f m)

/-- The public-coin randomized one-way communication complexity $R^\to_{1/3}(f^\oplus)$ of the
XOR function $f^\oplus(x, y) = f(x + y)$ with worst-case error at most $1/3$. -/
noncomputable def SketchComplexity {n : ℕ} (f : (Fin n → ZMod 2) → Bool) : ℕ :=
  sInf {m : ℕ | HasOneWayXORProtocol f m}

/-- A public-coin randomized $\mathbb{F}_2$-linear sketch of dimension $m$ for
$f : \mathbb{F}_2^n \to \{0, 1\}$ with worst-case two-sided error at most $1/3$. Arbitrary
(possibly rank-deficient) sketch matrices $A_\omega \in \mathbb{F}_2^{m \times n}$ and arbitrary
(possibly nonlinear) decoders $g_\omega : \mathbb{F}_2^m \to \{0, 1\}$ are permitted; any private
randomness of the decoder can be absorbed into the finite public-coin space `Fin numCoins`. -/
structure LinearSketch {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (m : ℕ) where
  /-- Number of public-coin outcomes. -/
  numCoins : ℕ
  /-- Probability distribution over public-coin outcomes. -/
  prob : Fin numCoins → ℝ
  /-- Probabilities are nonnegative. -/
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  /-- Probabilities sum to $1$ (forcing `0 < numCoins`). -/
  prob_sum : ∑ ω, prob ω = 1
  /-- Random $\mathbb{F}_2$-linear sketch matrix of size $m \times n$. -/
  mat : Fin numCoins → Matrix (Fin m) (Fin n) (ZMod 2)
  /-- Arbitrary (possibly nonlinear) decoder. -/
  decode : Fin numCoins → (Fin m → ZMod 2) → Bool
  /-- Worst-case success probability is at least $2/3$ on every input $z \in \mathbb{F}_2^n$. -/
  correct : ∀ z : Fin n → ZMod 2,
    (2 / 3 : ℝ) ≤ ∑ ω, if decode ω (mat ω *ᵥ z) = f z then prob ω else 0

/-- There exists a public-coin randomized $\mathbb{F}_2$-linear sketch of dimension $m$ for $f$
with worst-case error at most $1/3$. -/
def HasLinearSketch {n : ℕ} (f : (Fin n → ZMod 2) → Bool) (m : ℕ) : Prop :=
  Nonempty (LinearSketch f m)

/-- The public-coin randomized $\mathbb{F}_2$-linear sketch complexity
$R^{\mathbb{F}_2}_{\mathrm{lin}, 1/3}(f)$ with worst-case error at most $1/3$. -/
noncomputable def LinSketchComplexity {n : ℕ} (f : (Fin n → ZMod 2) → Bool) : ℕ :=
  sInf {m : ℕ | HasLinearSketch f m}

/-- Every function $f : \mathbb{F}_2^n \to \{0, 1\}$ admits a trivial $n$-bit deterministic
$\mathbb{F}_2$-linear sketch given by the identity matrix, ensuring the set in
`LinSketchComplexity` is nonempty. -/
@[category API, AMS 68]
theorem hasLinearSketch_dim {n : ℕ} (f : (Fin n → ZMod 2) → Bool) : HasLinearSketch f n := by
  refine ⟨⟨1, fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun _ ↦ 1, fun _ ↦ f, fun z ↦ ?_⟩⟩
  simp only [Matrix.one_mulVec, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_one, mul_one]
  norm_num

/-- Every $m$-bit randomized $\mathbb{F}_2$-linear sketch for $f$ induces an $m$-bit public-coin
randomized one-way protocol for $f^\oplus$: Alice sends $A_\omega x$ and Bob decodes
$A_\omega x + A_\omega y = A_\omega(x + y)$. -/
@[category API, AMS 68]
theorem hasOneWayXORProtocol_of_hasLinearSketch {n m : ℕ} {f : (Fin n → ZMod 2) → Bool}
    (h : HasLinearSketch f m) : HasOneWayXORProtocol f m := by
  rcases h with ⟨S⟩
  refine ⟨⟨S.numCoins, S.prob, S.prob_nonneg, S.prob_sum,
    fun ω x ↦ S.mat ω *ᵥ x, fun ω msg y ↦ S.decode ω (msg + S.mat ω *ᵥ y), fun x y ↦ ?_⟩⟩
  simpa only [← Matrix.mulVec_add] using S.correct (x + y)

/-- The randomized $\mathbb{F}_2$-linear sketch complexity of $f : \mathbb{F}_2^n \to \{0, 1\}$
never exceeds the ambient dimension $n$. -/
@[category API, AMS 68]
theorem linSketchComplexity_le_dim {n : ℕ} (f : (Fin n → ZMod 2) → Bool) :
    LinSketchComplexity f ≤ n :=
  Nat.sInf_le (hasLinearSketch_dim f)

/-- Public-coin randomized one-way communication complexity is always bounded above by
randomized $\mathbb{F}_2$-linear sketch complexity:
$R^\to_{1/3}(f^\oplus) \le R^{\mathbb{F}_2}_{\mathrm{lin}, 1/3}(f)$. -/
@[category API, AMS 68]
theorem sketchComplexity_le_linSketchComplexity {n : ℕ} (f : (Fin n → ZMod 2) → Bool) :
    SketchComplexity f ≤ LinSketchComplexity f := by
  have hne : {m : ℕ | HasLinearSketch f m}.Nonempty := ⟨n, hasLinearSketch_dim f⟩
  exact Nat.sInf_le (hasOneWayXORProtocol_of_hasLinearSketch (Nat.sInf_mem hne))

/-- In dimension $n = 0$, every Boolean function on $\mathbb{F}_2^0$ is constant and has
`LinSketchComplexity f = 0` and `SketchComplexity f = 0`. -/
@[category API, AMS 68]
theorem linSketchComplexity_zero_dim (f : (Fin 0 → ZMod 2) → Bool) :
    LinSketchComplexity f = 0 :=
  Nat.eq_zero_of_le_zero (linSketchComplexity_le_dim f)

/-- Open Problem 78 on the Sublinear Algorithms open problem list (Yaroslavtsev 2017;
Kannan–Mossel–Sanyal–Yaroslavtsev, CCC 2018, Conjecture 3): is randomized $\mathbb{F}_2$-linear
sketching optimal up to polylogarithmic factors for all total Boolean XOR functions? Combined with
`sketchComplexity_le_linSketchComplexity`, this asks whether there exist constants $C > 0$ and
$k \in \mathbb{N}$ such that every dimension $n \in \mathbb{N}$ and every total Boolean function
$f : \mathbb{F}_2^n \to \{0, 1\}$ satisfy
$$R^{\mathbb{F}_2}_{\mathrm{lin}, 1/3}(f) \le
  C \cdot R^\to_{1/3}(f^\oplus) \cdot \bigl(\log(R^\to_{1/3}(f^\oplus) + 2)\bigr)^k.$$
The shift $+ 2$ inside the logarithm ensures $\log(r + 2) > 1$ for all $r \ge 1$; when
$R^\to_{1/3}(f^\oplus) = 0$, the function $f$ must be constant, so
$R^{\mathbb{F}_2}_{\mathrm{lin}, 1/3}(f) = 0$ as well. -/
@[category research open, question, AMS 68]
theorem linear_sketching_optimal_for_xor :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod 2) → Bool),
      (LinSketchComplexity f : ℝ) ≤
        C * (SketchComplexity f : ℝ) * (Real.log ((SketchComplexity f : ℝ) + 2)) ^ k := by
  sorry

end LinearSketchingXor
