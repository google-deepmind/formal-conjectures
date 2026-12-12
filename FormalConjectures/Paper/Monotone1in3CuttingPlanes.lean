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
# Cutting Planes Immunity Barriers for Expanding Monotone 1-in-3 SAT

This file formalises sharp local and global Gomory–Chvátal Cutting Planes immunity conjectures
for high-girth expanding Monotone 1-in-3 SAT formulas ($x_a + x_b + x_c = 1$).

In *Its Map*, constructive Rainbow 3-Coloring proves arbitrary-rank Cutting Planes immunity
at the uniform fractional point $x^* = \mathbf{1}/3$ for every duplicate-free, distinct-variable,
Berge-2-cycle-free ($g_{\mathrm{hyp}} \ge 3$) formula with all-subsets vertex expansion
$|V(S')| \ge \frac{9}{5}|S'|$. The three open problems below ask:
1. Whether the sharp expansion threshold drops to $\beta > \frac{7}{4}$ for $g_{\mathrm{hyp}} \ge 3$.
2. Whether the sharp expansion threshold drops to $\beta > \frac{5}{3}$ for $g_{\mathrm{hyp}} \ge 4$.
3. Whether local $(r, \frac{9}{5})$-vertex expansion lifts to a global $\Omega(r)$ Chvátal rank
   lower bound against Cutting Planes refutations (`Global Rank-R D2(b)`).

*References:*
* W. Cook, C. R. Coullard, and G. Turán, "On the complexity of cutting-plane proofs,"
  *Discrete Applied Mathematics*, 18(1):25–38, 1987.
* J. Buresh-Oppenheim, N. Galesi, S. Hoory, A. Magen, and T. Pitassi, "Rank bounds and
  integrality gaps for cutting planes procedures," *Theory of Computing*, 2(4):65–90, 2006.
* M. Gutierrez, "Its Map: Formalized Algebraic–Integer Blindness Barriers for Monotone
  1-in-3 SAT in Pure Lean 4," https://github.com/its-miguel/dont-lie, 2026.
-/

@[expose] public section

namespace Monotone1in3CuttingPlanes

/-- A Monotone 1-in-3 SAT formula is a list of variable-index triples `(a, b, c)`. -/
abbrev Formula1in3 := List (ℕ × ℕ × ℕ)

/-- Variable membership in a 1-in-3 clause triple `(a, b, c)`. -/
def inClause (v : ℕ) (cl : ℕ × ℕ × ℕ) : Prop :=
  v = cl.1 ∨ v = cl.2.1 ∨ v = cl.2.2

/-- All three variables in a clause are pairwise distinct. -/
def DistinctVarsClause (cl : ℕ × ℕ × ℕ) : Prop :=
  cl.1 ≠ cl.2.1 ∧ cl.1 ≠ cl.2.2 ∧ cl.2.1 ≠ cl.2.2

/-- Every clause in `F` has three pairwise distinct variables. -/
def AllDistinctVars (F : Formula1in3) : Prop :=
  ∀ cl ∈ F, DistinctVarsClause cl

/-- No Berge 2-cycle ($g_{\mathrm{hyp}} \ge 3$): no two distinct clauses share two variables. -/
def NoBerge2Cycle (F : Formula1in3) : Prop :=
  ∀ c₁ ∈ F, ∀ c₂ ∈ F, ∀ u v : ℕ,
    u ≠ v → inClause u c₁ → inClause v c₁ → inClause u c₂ → inClause v c₂ → c₁ = c₂

/-- No Berge 3-cycle ($g_{\mathrm{hyp}} \ge 4$): no three distinct clauses form a 3-cycle
through three distinct vertices. -/
def NoBerge3Cycle (F : Formula1in3) : Prop :=
  ∀ c₁ ∈ F, ∀ c₂ ∈ F, ∀ c₃ ∈ F, ∀ u v w : ℕ,
    u ≠ v → v ≠ w → w ≠ u →
    c₁ ≠ c₂ → c₂ ≠ c₃ → c₃ ≠ c₁ →
    inClause u c₁ → inClause v c₁ →
    inClause v c₂ → inClause w c₂ →
    inClause w c₃ → inClause u c₃ → False

/-- The finite set of variables occurring in a formula `F`. -/
def formulaVars (F : Formula1in3) : Finset ℕ :=
  F.foldr (fun cl s => insert cl.1 (insert cl.2.1 (insert cl.2.2 s))) ∅

/-- An integer linear inequality $\sum_{(c, v) \in \text{coeffs}} c \cdot x_v \le \text{rhs}$. -/
structure IntLinearIneq where
  coeffs : List (ℤ × ℕ)
  rhs : ℤ
  deriving DecidableEq, Repr

/-- Scale an inequality by an integer multiplier `lam`. -/
def scaleIneq (lam : ℤ) (ineq : IntLinearIneq) : IntLinearIneq :=
  ⟨ineq.coeffs.map (fun (c, v) => (lam * c, v)), lam * ineq.rhs⟩

/-- Add two integer linear inequalities. -/
def addIneq (i₁ i₂ : IntLinearIneq) : IntLinearIneq :=
  ⟨i₁.coeffs ++ i₂.coeffs, i₁.rhs + i₂.rhs⟩

/-- Merge a `(c, v)` term into an associative list of `(coeff, var)` pairs, dropping zeros. -/
def insertTerm (c : ℤ) (v : ℕ) : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else
      (c', v') :: insertTerm c v rest

/-- Combine duplicate variable terms and drop zero coefficients. -/
def simplifyCoeffs : List (ℤ × ℕ) → List (ℤ × ℕ)
  | [] => []
  | (c, v) :: rest => insertTerm c v (simplifyCoeffs rest)

/-- Scaled evaluation of a linear form at the uniform fractional point $x^* = \mathbf{1}/3$,
multiplied by $3$: $3 \cdot \sum c_i x^*_{v_i} = \sum c_i$. -/
def evalOneThirdScaled (coeffs : List (ℤ × ℕ)) : ℤ :=
  (coeffs.map Prod.fst).sum

/-- Gomory–Chvátal Cutting Planes derivation of Chvátal rank at most `r` over a Monotone
1-in-3 SAT formula `F` on variables `0, ..., n - 1`. Each application of `gomory_chvatal`
increments the rank by `1`. -/
inductive CPDerivableRank (F : Formula1in3) (n : ℕ) : ℕ → IntLinearIneq → Prop where
  | empty : CPDerivableRank F n 0 ⟨[], 0⟩
  | clause_upper (cl : ℕ × ℕ × ℕ) (hcl : cl ∈ F) :
      CPDerivableRank F n 0 ⟨[(1, cl.1), (1, cl.2.1), (1, cl.2.2)], 1⟩
  | clause_lower (cl : ℕ × ℕ × ℕ) (hcl : cl ∈ F) :
      CPDerivableRank F n 0 ⟨[(-1, cl.1), (-1, cl.2.1), (-1, cl.2.2)], -1⟩
  | box_upper (v : ℕ) (hv : v < n) :
      CPDerivableRank F n 0 ⟨[(1, v)], 1⟩
  | box_lower (v : ℕ) (hv : v < n) :
      CPDerivableRank F n 0 ⟨[(-1, v)], 0⟩
  | rank_mono {r : ℕ} {ineq : IntLinearIneq} :
      CPDerivableRank F n r ineq →
      CPDerivableRank F n (r + 1) ineq
  | scale {r : ℕ} (lam : ℤ) (ineq : IntLinearIneq) (hlam : 0 ≤ lam) :
      CPDerivableRank F n r ineq →
      CPDerivableRank F n r (scaleIneq lam ineq)
  | add {r : ℕ} (i₁ i₂ : IntLinearIneq) :
      CPDerivableRank F n r i₁ →
      CPDerivableRank F n r i₂ →
      CPDerivableRank F n r (addIneq i₁ i₂)
  | simplify {r : ℕ} (ineq : IntLinearIneq) :
      CPDerivableRank F n r ineq →
      CPDerivableRank F n r ⟨simplifyCoeffs ineq.coeffs, ineq.rhs⟩
  | gomory_chvatal {r : ℕ} (d : ℤ) (ineq : IntLinearIneq) (hd : 0 < d)
      (hdiv : ∀ p ∈ ineq.coeffs, p.1 % d = 0) :
      CPDerivableRank F n r ineq →
      CPDerivableRank F n (r + 1) ⟨ineq.coeffs.map (fun (c, v) => (c / d, v)), ineq.rhs / d⟩

/-- Arbitrary-rank Gomory–Chvátal Cutting Planes derivability over `F`. -/
def CPDerivable (F : Formula1in3) (n : ℕ) (ineq : IntLinearIneq) : Prop :=
  ∃ r : ℕ, CPDerivableRank F n r ineq

/-- Sanity check: the cyclic 3-clause witness `[(0, 1, 2), (2, 3, 4), (4, 5, 0)]` has
distinct variables per clause, no Berge 2-cycle, and 6 variables across 3 clauses. -/
@[category test, AMS 5 68]
theorem cycle3_witness_valid :
    let S : Formula1in3 := [(0, 1, 2), (2, 3, 4), (4, 5, 0)]
    S.Nodup ∧ AllDistinctVars S ∧ NoBerge2Cycle S ∧ (formulaVars S).card = 6 := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · intro cl hcl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl <;> simp [DistinctVarsClause]
  · intro c₁ hc₁ c₂ hc₂ u v huv hu₁ hv₁ hu₂ hv₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₁ hc₂
    rcases hc₁ with rfl | rfl | rfl <;> rcases hc₂ with rfl | rfl | rfl <;>
      simp [inClause] at hu₁ hv₁ hu₂ hv₂ <;> first | rfl | omega

/-- Sanity check: the degenerate single-clause formula `[(0, 0, 0)]` admits a rank-1
Cutting Planes refutation `0 ≤ -1` via divisor-3 Gomory–Chvátal rounding. -/
@[category test, AMS 5 68]
theorem triple_literal_cp_rank1_refutable :
    CPDerivableRank [(0, 0, 0)] 1 1 ⟨[], -1⟩ := by
  have hup0 : CPDerivableRank [(0, 0, 0)] 1 0 ⟨[(3, 0)], 1⟩ :=
    CPDerivableRank.simplify _ (CPDerivableRank.clause_upper (0, 0, 0) List.mem_cons_self)
  have hlo0 : CPDerivableRank [(0, 0, 0)] 1 0 ⟨[(-3, 0)], -1⟩ :=
    CPDerivableRank.simplify _ (CPDerivableRank.clause_lower (0, 0, 0) List.mem_cons_self)
  have hup1 : CPDerivableRank [(0, 0, 0)] 1 1 ⟨[(1, 0)], 0⟩ :=
    CPDerivableRank.gomory_chvatal 3 _ (by omega) (by simp) hup0
  have hlo1 : CPDerivableRank [(0, 0, 0)] 1 1 ⟨[(-1, 0)], -1⟩ :=
    CPDerivableRank.gomory_chvatal 3 _ (by omega) (by simp) hlo0
  exact CPDerivableRank.simplify _ (CPDerivableRank.add _ _ hup1 hlo1)

/--
**Sharp Local Cutting Planes Immunity for $g_{\mathrm{hyp}} \ge 3$ ($\beta > 7/4$):**
Every duplicate-free, distinct-variable, Berge-2-cycle-free Monotone 1-in-3 SAT formula $S$
whose nonempty subformulas $S' \subseteq S$ satisfy the strict vertex-expansion bound
$|V(S')| > \frac{7}{4} |S'|$ (i.e., $7 |S'| < 4 |V(S')|$) is immune at $x^* = \mathbf{1}/3$
to arbitrary-rank Gomory–Chvátal Cutting Planes.

This tightens the Lean-verified $\beta = \frac{9}{5}$ Rainbow 3-Coloring theorem down to the
sharp empirical threshold $\beta_*(3) = \frac{7}{4}$ observed in *Its Map*.
-/
@[category research open, AMS 5 68]
theorem cp_immunity_g3_sharp {S : Formula1in3} {n : ℕ}
    (hNodup : S.Nodup)
    (hDist : AllDistinctVars S)
    (hNo2 : NoBerge2Cycle S)
    (hExp : ∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
      7 * S'.length < 4 * (formulaVars S').card)
    {ineq : IntLinearIneq} (hDer : CPDerivable S n ineq) :
    evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs := by
  sorry

/--
**Sharp Local Cutting Planes Immunity for $g_{\mathrm{hyp}} \ge 4$ ($\beta > 5/3$):**
Every duplicate-free, distinct-variable Monotone 1-in-3 SAT formula $S$ with hypergraph girth
$g_{\mathrm{hyp}}(S) \ge 4$ (`NoBerge2Cycle S ∧ NoBerge3Cycle S`) whose nonempty subformulas
$S' \subseteq S$ satisfy the strict vertex-expansion bound $|V(S')| > \frac{5}{3} |S'|$
(i.e., $5 |S'| < 3 |V(S')|$) is immune at $x^* = \mathbf{1}/3$ to arbitrary-rank
Gomory–Chvátal Cutting Planes.
-/
@[category research open, AMS 5 68]
theorem cp_immunity_g4_sharp {S : Formula1in3} {n : ℕ}
    (hNodup : S.Nodup)
    (hDist : AllDistinctVars S)
    (hNo2 : NoBerge2Cycle S)
    (hNo3 : NoBerge3Cycle S)
    (hExp : ∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ S) → S' ≠ [] →
      5 * S'.length < 3 * (formulaVars S').card)
    {ineq : IntLinearIneq} (hDer : CPDerivable S n ineq) :
    evalOneThirdScaled ineq.coeffs ≤ 3 * ineq.rhs := by
  sorry

/--
**Global Iterated Rank-$R$ Cutting Planes Immunity (proposed formalization of D2(b)):**
This theorem is a proposed deterministic formalization of Open Obstruction 1 (`Global Iterated
Rank-$R$ D2(b)`) from §6 of *Its Map*.

There exists a universal constant $d > 0$ such that for every duplicate-free, distinct-variable
Monotone 1-in-3 SAT formula $F$ with hypergraph girth $g_{\mathrm{hyp}}(F) \ge 4$ and local
$(r, \frac{9}{5})$-vertex expansion (every nonempty subformula $S' \subseteq F$ with
$|S'| \le r$ satisfies $9 |S'| \le 5 |V(S')|$), no Gomory–Chvátal Cutting Planes derivation
of Chvátal rank $R$ with $d \cdot R \le r$ can refute $F$ (derive $0 \le -1$).

*Relation to the $\Omega(n)$ bound in §6 of Its Map:* §6 states the target global rank bound
as $R = \Omega(n)$ on high-girth expanding $n$-variable formulas near the critical density
$\alpha_c \approx 0.6263$. Parameterizing the statement by the local expansion radius $r$
separates the deterministic Cutting Planes rank lower bound ($R = \Omega(r)$) from the
probabilistic/combinatorial hypothesis that a formula family on $n$ variables achieves linear
local $(r, \frac{9}{5})$-vertex expansion with $r = \Theta(n)$ (under which $d \cdot R \le r$
recovers $R = \Omega(n)$).
-/
@[category research open, AMS 5 68]
theorem global_rank_cp_immunity :
    ∃ d : ℕ, 0 < d ∧
      ∀ (F : Formula1in3) (n r R : ℕ),
        F.Nodup →
        AllDistinctVars F →
        NoBerge2Cycle F →
        NoBerge3Cycle F →
        (∀ S' : Formula1in3, S'.Nodup → (∀ cl ∈ S', cl ∈ F) → S' ≠ [] → S'.length ≤ r →
          9 * S'.length ≤ 5 * (formulaVars S').card) →
        d * R ≤ r →
        ¬ CPDerivableRank F n R ⟨[], -1⟩ := by
  sorry

end Monotone1in3CuttingPlanes
