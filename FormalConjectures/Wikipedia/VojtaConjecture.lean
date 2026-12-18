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
# Vojta's conjecture on projective space

Vojta's main conjecture [Vo11, Conjecture 14.6] says the following. Let $k$ be a number field,
let $S \supseteq S_\infty$ be a finite set of places of $k$, let $X$ be a smooth projective variety
over $k$ with canonical line sheaf $\mathcal{K}$, let $D$ be a normal crossings divisor on $X$ and
let $\mathcal{A}$ be an ample line sheaf on $X$. Then for every $\varepsilon > 0$ there is a
proper Zariski-closed subset $Z \subsetneq X$ such that for every $C \in \mathbb{R}$
$$m_S(D, x) + h_{\mathcal{K}, k}(x) \le \varepsilon\, h_{\mathcal{A}, k}(x) + C$$
for almost all $x \in (X \setminus Z)(k)$.

Mathlib does not yet have canonical sheaves, Weil functions or heights on general varieties, so
we state the conjecture for $X = \mathbb{P}^n_k$, where everything can be written down with
homogeneous polynomials and the Weil heights of `Mathlib.NumberTheory.Height`:

* $\mathcal{K} = \mathcal{O}(-n-1)$, so with $\mathcal{A} = \mathcal{O}(1)$ the inequality reads
  $m_S(D, x) \le (n + 1 + \varepsilon)\, h_k(x) + C$ (see also the Wikipedia article);
* $D = \sum_j V(F_j)$ for homogeneous forms $F_j$ whose zero sets cross normally
  (`IsStrictNormalCrossings`), see [Vo11, Definition 14.4];
* for a homogeneous form $F$ of degree $d$ and a place $v$, the function
  $\lambda_{F, v}(x) = -\log(\|F(x)\|_v / \max_i \|x_i\|_v^d)$ is a Weil function for $V(F)$
  (this follows from [Vo11, Theorem 8.8 (a), (c), (f)]; for $d = 1$ it is [Vo11, (7.9.1)]), and
  $m_S(V(F), x) = \sum_{v \in S} \lambda_{F, v}(x)$ [Vo11, Definition 7.10]. Since Weil
  functions are only defined up to a bounded function, this choice only changes the constant $C$.

Norms and heights are normalised as in [Vo11, (1.1), (2.3)]: $h_k$ is the height relative to
$k$, which is Mathlib's `Height.logHeight`. At a complex place $\|x\|_v = |\sigma(x)|^2$; this is
accounted for by the factor `w.mult` below. Taking $S = S_\infty \cup T$ for a finite set $T$ of
finite places covers every finite $S \supseteq S_\infty$.

Points of $\mathbb{P}^n(k)$ are nonzero vectors $x \in k^{n+1}$; both sides of the inequality are
invariant under scaling, and "finitely many points" means that the exceptional vectors span
finitely many lines.

The case $n = 1$ is Roth's theorem and the case where all $F_j$ are linear is Schmidt's subspace
theorem; both are stated below as solved variants. Vojta writes that the conjecture is known for
curves and, through Schmidt's subspace theorem, for hyperplanes (discussion after
[Vo11, Conjecture 14.6]), and that the method of Corvaja and Zannier "did not provide the full
strength of Conjecture 14.6, even when $X = \mathbb{P}^n$" [Vo11, §20].

Vojta's conjecture with $1$-truncated counting functions [Vo11, Conjecture 22.5] for
$X = \mathbb{P}^1$ and three points is equivalent to the $abc$ conjecture (`ABC.abc`), see
[Vo11, §22]; that version is not formalised here.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Vojta%27s_conjecture)
- [Vo11] P. Vojta, *Diophantine approximation and Nevanlinna theory*, in *Arithmetic Geometry*
  (Cetraro, 2007), Lecture Notes in Math. **2009**, Springer (2011), 111–224,
  [doi:10.1007/978-3-642-15945-9_3](https://doi.org/10.1007/978-3-642-15945-9_3),
  [author's copy](https://math.berkeley.edu/~vojta/cime/cime.pdf).
-/

@[expose] public section

namespace VojtaConjecture

open MvPolynomial NumberField Height

variable {K : Type*} [Field K] [NumberField K] {n q : ℕ}

/-- The Weil function $\lambda_{F, v}(x) = \log(\max_i v(x_i)^{\deg F} / v(F(x)))$ of the
hypersurface $V(F) \subseteq \mathbb{P}^n$ at an absolute value `v`, evaluated at the point
with homogeneous coordinates `x`. -/
noncomputable def localWeil (v : AbsoluteValue K ℝ) (F : MvPolynomial (Fin (n + 1)) K)
    (x : Fin (n + 1) → K) : ℝ :=
  Real.log ((⨆ i, v (x i)) ^ F.totalDegree / v (eval x F))

/-- The proximity function $m_S(V(F), x) = \sum_{v \in S} \lambda_{F, v}(x)$ for
$S = S_\infty \cup T$, with the normalisation of [Vo11, (1.1)]: a complex place is counted with
multiplicity `2`. -/
noncomputable def proximity (T : Finset (FinitePlace K)) (F : MvPolynomial (Fin (n + 1)) K)
    (x : Fin (n + 1) → K) : ℝ :=
  ∑ w : InfinitePlace K, w.mult * localWeil w.1 F x + ∑ v ∈ T, localWeil v.1 F x

/-- The hypersurfaces $V(F_j) \subseteq \mathbb{P}^n$ form a divisor with strict normal crossings
[Vo11, Definition 14.4]: at every point $x$ of $\mathbb{P}^n(\overline{K})$ the gradients of the
$F_j$ vanishing at $x$ are linearly independent.

By Euler's formula these gradients lie in the cotangent space of $\mathbb{P}^n$ at $x$, so this
says that every $V(F_j)$ is smooth and that they meet transversally. For $n \ge 1$ it also forces
the $F_j$ to be squarefree and pairwise without common factors, so that $\sum_j V(F_j)$ is
reduced. -/
def IsStrictNormalCrossings (F : Fin q → MvPolynomial (Fin (n + 1)) K) : Prop :=
  ∀ x : Fin (n + 1) → AlgebraicClosure K, x ≠ 0 →
    LinearIndependent (AlgebraicClosure K)
      (fun j : {j : Fin q // eval x ((F j).map (algebraMap K (AlgebraicClosure K))) = 0} ↦
        fun i ↦ eval x (pderiv i ((F j).map (algebraMap K (AlgebraicClosure K)))))

/-- The linear form $a_0 X_0 + \dots + a_n X_n$. -/
noncomputable def linearForm (a : Fin (n + 1) → K) : MvPolynomial (Fin (n + 1)) K :=
  ∑ i, C (a i) * X i

/-- The set of points of $\mathbb{P}^n(K)$, as lines in $K^{n+1}$, spanned by the vectors in `s`.
-/
def lines (s : Set (Fin (n + 1) → K)) : Set (Submodule K (Fin (n + 1) → K)) :=
  (fun x ↦ Submodule.span K {x}) '' s

/-- **Vojta's conjecture for $\mathbb{P}^n$** [Vo11, Conjecture 14.6 (b)]. Let $D = \sum_j V(F_j)$
be a divisor with strict normal crossings on $\mathbb{P}^n_K$, $n \ge 1$. For every
$\varepsilon > 0$ there is a nonzero homogeneous polynomial $G$, so that $Z = V(G)$ is a proper
Zariski-closed subset of $\mathbb{P}^n$, such that for every finite set $S \supseteq S_\infty$ of
places and every $C$ only finitely many points
$x \in \mathbb{P}^n(K) \setminus (Z \cup \operatorname{Supp} D)$ satisfy
$$\sum_j m_S(V(F_j), x) > (n + 1 + \varepsilon)\, h_K(x) + C.$$
The exceptional set depends only on the variety, the divisor, the ample sheaf, and
$\varepsilon$, not on $S$. -/
@[category research open, AMS 11 14]
theorem vojta_projective_space (hn : 1 ≤ n) (F : Fin q → MvPolynomial (Fin (n + 1)) K)
    (hF : ∀ j, ∃ d, 0 < d ∧ (F j).IsHomogeneous d) (hD : IsStrictNormalCrossings F)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ G : MvPolynomial (Fin (n + 1)) K, G ≠ 0 ∧ (∃ e, G.IsHomogeneous e) ∧
      ∀ (T : Finset (FinitePlace K)) (C : ℝ),
        (lines {x | x ≠ 0 ∧ eval x G ≠ 0 ∧ (∀ j, eval x (F j) ≠ 0) ∧
          (n + 1 + ε) * logHeight x + C < ∑ j, proximity T (F j) x}).Finite := by
  sorry

/-- **Vojta's conjecture for $\mathbb{P}^1$** is a theorem: for curves of genus $0$ it follows from
Roth's theorem (discussion after [Vo11, Conjecture 14.6]); compare the formulation of Roth's
theorem in [Vo11, Theorem 3.5] and its extension to algebraic $\alpha_v$ in [Vo11, Theorem 3.3].

The linked Palomar entry proves the Subspace Theorem for linear forms over a finite extension
$L / K$, with several forms at each place in general position, as
`NumberField.exists_finset_submodule_of_generalProd_le`. For two variables this is Roth's theorem;
see also `NumberField.finite_setOf_prod_min_one_le_card_two`. The entry has no statement for
forms $F_j$ of higher degree. The statement here follows from it by the argument below, which the
entry does not formalise.
* Let $L$ be a splitting field of $\prod_j F_j$ over $K$ and write $F_j = c_j \prod_k \ell_{jk}$
  with linear forms $\ell_{jk}$ over $L$. By Euler's formula, `IsStrictNormalCrossings` forces each
  $F_j$ to be squarefree and the $F_j$ to be pairwise coprime. So the $\ell_{jk}$ are pairwise
  non-proportional, that is, in general position.
* At each place $v$ of $K$ choose an absolute value $w$ of $L$ over $v$. Since $F_j(x) \in K$, we
  have $w(F_j(x)) = v(F_j(x))$, hence
  $\lambda_{F_j, v}(x) = -\sum_k \log (w(\ell_{jk}(x)) / \max_i v(x_i)) - \log w(c_j)$.
  So $\sum_j m_S(V(F_j), x) = -\log P(x) - c_0$. Here $P(x)$ is the product of the Palomar theorem
  over all $\ell_{jk}$ and the places in $S$, and $c_0$ does not depend on $x$.
* Apply the Palomar theorem with $\varepsilon / 2$. It gives finitely many lines. Let $G$ be the
  product of linear forms vanishing on them. For a given $C$, the inequality in the statement gives
  $P(x) \le H(x)^{-2 - \varepsilon / 2}$ once $H(x)$ is larger than a bound that depends on $C$.
  The remaining $x$ have bounded height, so there are finitely many of them by Northcott's theorem.

[Vo11, p. 121 and p. 135] use the same base change for algebraic $\alpha_v$ and for hyperplanes
with algebraic coefficients. -/
@[category research solved, AMS 11 14, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-25-000022"]
theorem vojta_projective_space.variants.projective_line
    (F : Fin q → MvPolynomial (Fin 2) K)
    (hF : ∀ j, ∃ d, 0 < d ∧ (F j).IsHomogeneous d) (hD : IsStrictNormalCrossings F)
    (T : Finset (FinitePlace K)) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : MvPolynomial (Fin 2) K, G ≠ 0 ∧ (∃ e, G.IsHomogeneous e) ∧ ∀ C : ℝ,
      (lines {x | x ≠ 0 ∧ eval x G ≠ 0 ∧ (∀ j, eval x (F j) ≠ 0) ∧
        (1 + 1 + ε) * logHeight x + C < ∑ j, proximity T (F j) x}).Finite := by
  sorry

/-- **Schmidt's subspace theorem** in the form of [Vo11, Theorem 7.11]: Vojta's conjecture holds
for $\mathbb{P}^n$ and a sum of hyperplanes $H_j = V(a_j \cdot x)$ in general position, with an
exceptional set that is a finite union of proper linear subspaces. Hyperplanes are in general
position [Vo11, Definition 7.1] exactly when any at most $n + 1$ of the $a_j$ are linearly
independent. For hyperplanes this is the same as normal crossings (discussion after
[Vo11, Conjecture 14.2]).

The linked Palomar entry states this multiplicatively and without the constant $c$, as
`NumberField.exists_finset_submodule_of_generalProd_le` with the extension field equal to $K$.
Taking logarithms, using $\varepsilon / 2$ in place of $\varepsilon$ and adding the finitely many
points of bounded height (Northcott's theorem) gives the statement here, as in the last step for
`vojta_projective_space.variants.projective_line`. -/
@[category research solved, AMS 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-09-25-000022"]
theorem vojta_projective_space.variants.schmidt_subspace (hn : 1 ≤ n)
    (a : Fin q → Fin (n + 1) → K)
    (ha : ∀ J : Finset (Fin q), J.card ≤ n + 1 → LinearIndependent K (fun j : J ↦ a j))
    (T : Finset (FinitePlace K)) (ε : ℝ) (hε : 0 < ε) (c : ℝ) :
    ∃ L : Finset (Fin (n + 1) → K), 0 ∉ L ∧ ∀ x : Fin (n + 1) → K, x ≠ 0 →
      (∀ l ∈ L, l ⬝ᵥ x ≠ 0) → (∀ j, a j ⬝ᵥ x ≠ 0) →
        ∑ j, proximity T (linearForm (a j)) x ≤ (n + 1 + ε) * logHeight x + c := by
  sorry

/- ### Tests and basic API -/

omit [NumberField K] in
/-- Evaluating a linear form is the dot product. -/
@[category API, AMS 11]
theorem eval_linearForm (a x : Fin (n + 1) → K) : eval x (linearForm a) = a ⬝ᵥ x := by
  simp [linearForm, dotProduct]

omit [NumberField K] in
/-- The two coordinate points $0$ and $\infty$ of $\mathbb{P}^1$ form a divisor with strict normal
crossings. -/
@[category test, AMS 11 14]
theorem isStrictNormalCrossings_coordinates :
    IsStrictNormalCrossings (K := K) (n := 1) ![X 0, X 1] := by
  intro x _
  have hF : ∀ j : Fin 2, (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) K) j = X j := by
    intro j; fin_cases j <;> rfl
  have key : ∀ j i : Fin 2,
      eval x (pderiv i (((![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) K) j).map
        (algebraMap K (AlgebraicClosure K)))) =
        (Pi.single j (1 : AlgebraicClosure K) : Fin 2 → AlgebraicClosure K) i := by
    intro j i
    rw [hF, map_X, pderiv_X]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [key]
  convert (Pi.basisFun (AlgebraicClosure K) (Fin 2)).linearIndependent.comp _
    Subtype.val_injective using 1
  ext j i
  simp

omit [NumberField K] in
/-- A double point is not a divisor with strict normal crossings: the gradient of $X_0^2$
vanishes at $[0 : 1]$. -/
@[category test, AMS 11 14]
theorem not_isStrictNormalCrossings_sq :
    ¬ IsStrictNormalCrossings (K := K) (n := 1) ![(X 0 : MvPolynomial (Fin 2) K) ^ 2] := by
  intro h
  have hx : (![0, 1] : Fin 2 → AlgebraicClosure K) ≠ 0 := by
    intro h0; simpa using congrFun h0 1
  have hzero : eval ![0, 1] (((![(X 0 : MvPolynomial (Fin 2) K) ^ 2] : Fin 1 → _) 0).map
      (algebraMap K (AlgebraicClosure K))) = 0 := by simp
  refine (h _ hx).ne_zero ⟨0, hzero⟩ ?_
  funext i
  simp [pderiv_X]

end VojtaConjecture
