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
# Polynomial-time computability of comparisons of sums of square roots

This file formalizes the "Square-root sum problem"
which asks if one can decide in polynomial time on a Turing machine
whether the sum of the square roots of a list of naturals
is at most a cutoff (or alternatively, at most another such sum).

This problem is relevant to questions in computational geometry
(for example, in determining which of two polygonal paths in Euclidean space is longer).

Wikipedia states the problem for positive integers, an integer threshold, and lists of
equal length.
The versions here allow zeros, a natural-number threshold, and lists of any length.
This slightly more general formulation can be reduced to the fixed length form
(by removing zeros and introducing copies of $\sqrt{4}$ to the longer list and
$\sqrt{1} + \sqrt{1}$ to the shorter one).

*References:*
- [Wikipedia: List of unsolved problems in computer science](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_computer_science)
- [Wikipedia: Square-root sum problem](https://en.wikipedia.org/wiki/Square-root_sum_problem)

-/

@[expose] public section

namespace PolyTime

open ComplexityTheory Real

/--
**The square-root sum problem (single sum version)**

A decision problem that asks, of a list of natural numbers and a threshold,
whether the sum of the square roots of the elements of the list is at most that threshold.

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Square-root_sum_problem) -/
noncomputable def squareRootSum (l : List ℕ) (t : ℕ) : Bool :=
  decide ((l.map fun n => √(n : ℝ)).sum ≤ t)

/--
**Is the square-root sum problem polynomial time (single sum version)?**

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Square-root_sum_problem) -/
@[category research open, question, AMS 68]
theorem isPolyTime_squareRootSum :
    IsPolyTime (Function.uncurry squareRootSum) := by
  sorry

/--
**The square-root sum problem (two sum version)**

A decision problem that asks, of two lists of natural numbers,
whether the sum of the square roots of the elements of the first list
is at most the corresponding sum for the second list.

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Square-root_sum_problem) -/
noncomputable def squareRootSumTwoSided (l₁ l₂ : List ℕ) : Bool :=
  decide ((l₁.map fun n => √(n : ℝ)).sum ≤ (l₂.map fun n => √(n : ℝ)).sum)

/--
**Is the square-root sum problem polynomial time (two sum version)?**

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Square-root_sum_problem) -/
@[category research open, question, AMS 68]
theorem isPolyTime_squareRootSumTwoSided :
    IsPolyTime (Function.uncurry squareRootSumTwoSided) := by
  sorry

section TwoSidedReductionHelpers

open BitstringEncoding Computability StateTransition Turing

section Helpers

@[category API, AMS 68]
private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private noncomputable def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private noncomputable def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

@[category API, AMS 68]
private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

end Helpers

section Composition

private def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

@[category API, AMS 68]
private lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih v (Function.update S k' (f v :: S k'))
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_cons] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | peek k' f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v (S k').head?) S
  | pop k' f q ih =>
      simp only [TM2.stepAux, stmtMaxPushes]
      have h1 := ih (f v (S k').head?) (Function.update S k' (S k').tail)
      by_cases hk : k = k'
      · subst hk
        simp only [Function.update_self, List.length_tail] at h1
        omega
      · simp only [Function.update_of_ne hk] at h1
        omega
  | load f q ih =>
      simpa [TM2.stepAux, stmtMaxPushes] using ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [TM2.stepAux, stmtMaxPushes]
      cases f v
      · simp only [cond_false]
        have := ih₂ v S
        omega
      · simp only [cond_true]
        have := ih₁ v S
        omega
  | goto f => simp [TM2.stepAux, stmtMaxPushes]
  | halt => simp [TM2.stepAux, stmtMaxPushes]

private def maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

@[category API, AMS 68]
private lemma stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ maxPushes tm := by
  unfold maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

@[category API, AMS 68]
private lemma iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * maxPushes tm
  | 0, c, c', h => by
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h
      simp
  | steps + 1, ⟨cl, cv, cs⟩, c', h => by
      rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[steps] (tm.step ⟨cl, cv, cs⟩) = some c' at h
      cases cl with
      | none =>
          have hstep : tm.step ⟨none, cv, cs⟩ = none := rfl
          rw [hstep, iterate_bind_none] at h
          nomatch h
      | some l =>
          have hstep : tm.step ⟨some l, cv, cs⟩ = some (TM2.stepAux (tm.m l) cv cs) := rfl
          rw [hstep] at h
          have hih := iterate_step_stk_length_le tm k steps (TM2.stepAux (tm.m l) cv cs) c' h
          have hone := stepAux_stk_length_le (tm.m l) cv cs k
          have hmax := stmtMaxPushes_le_maxPushes tm l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * maxPushes tm := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * maxPushes tm :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + maxPushes tm + steps * maxPushes tm :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * maxPushes tm := by
                rw [Nat.succ_mul]; omega

@[category API, AMS 68]
private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

private noncomputable def outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C (maxPushes h.tm)

@[category API, AMS 68]
private lemma output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ (outputPoly h).eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
    (initList h.tm (List.map h.inputAlphabet.invFun (eα a)))
    (haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a))))
    hout.evals_in_steps
  have hhalt : ((haltList h.tm (List.map h.outputAlphabet.invFun (eβ (f a)))).stk h.tm.k₁).length =
      (eβ (f a)).length := by
    simp [haltList]
  have hinit : ((initList h.tm (List.map h.inputAlphabet.invFun (eα a))).stk h.tm.k₁).length ≤
      (eα a).length := by
    have h1 := initList_stk_length_le h.tm (List.map h.inputAlphabet.invFun (eα a)) h.tm.k₁
    simpa using h1
  rw [hhalt] at hlen
  have hsteps : hout.steps ≤ h.time.eval (eα a).length := hout.steps_le_m
  have hmul : hout.steps * maxPushes h.tm ≤ h.time.eval (eα a).length * maxPushes h.tm :=
    Nat.mul_le_mul_right _ hsteps
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

private inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

private inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

private def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

private def embedLeft {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₁.Γ M₁.Λ M₁.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.left k) (fun s => f s.2.1) (embedLeft q)
  | .peek k f q => .peek (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .pop k f q => .pop (.left k) (fun s o => (s.1, f s.2.1 o, s.2.2)) (embedLeft q)
  | .load f q => .load (fun s => (s.1, f s.2.1, s.2.2)) (embedLeft q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.1) (embedLeft q₁) (embedLeft q₂)
  | .goto f => .goto (fun s => .left (f s.2.1))
  | .halt => .goto (fun _ => .rev1)

private def embedRight {βΓ : Type} {M₁ M₂ : FinTM2} :
    TM2.Stmt M₂.Γ M₂.Λ M₂.σ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ)
  | .push k f q => .push (.right k) (fun s => f s.2.2) (embedRight q)
  | .peek k f q => .peek (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .pop k f q => .pop (.right k) (fun s o => (s.1, s.2.1, f s.2.2 o)) (embedRight q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (embedRight q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2.2) (embedRight q₁) (embedRight q₂)
  | .goto f => .goto (fun s => .right (f s.2.2))
  | .halt => .goto (fun _ => .done)

private def mkCompStk {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    ∀ k : CompStack M₁.K M₂.K, List (CompΓ βΓ M₁ M₂ k)
  | .scratch => scr
  | .left k₁ => S₁ k₁
  | .right k₂ => S₂ k₂

@[category API, AMS 68]
private lemma update_mkCompStk_left {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₁.K) (l : List (M₁.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.left k) l =
      mkCompStk scr (Function.update S₁ k l) S₂ := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl
  | right k' => simp [mkCompStk, Function.update]; rfl

@[category API, AMS 68]
private lemma update_mkCompStk_right {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k))
    (k : M₂.K) (l : List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) (.right k) l =
      mkCompStk scr S₁ (Function.update S₂ k l) := by
  funext x
  cases x with
  | scratch => simp [mkCompStk, Function.update]; rfl
  | left k' => simp [mkCompStk, Function.update]; rfl
  | right k' =>
      by_cases h : k' = k
      · subst h; simp [mkCompStk, Function.update]; rfl
      · simp [mkCompStk, Function.update, h]; rfl

@[category API, AMS 68]
private lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

@[category API, AMS 68]
private lemma stepAux_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₁.Γ M₁.Λ M₁.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₁ S₁
    TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .rev1 .left), (vo, r.var, v₂), mkCompStk scr r.stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih v₁ (Function.update S₁ k (f v₁ :: S₁ k))
  | peek k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
      simp only [embedLeft, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_left]
      exact ih (f v₁ (S₁ k).head?) (Function.update S₁ k (S₁ k).tail)
  | load f q ih =>
      simp only [embedLeft, TM2.stepAux]
      exact ih (f v₁) S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedLeft, TM2.stepAux]
      cases f v₁
      · exact ih₂ v₁ S₁
      · exact ih₁ v₁ S₁
  | goto f => simp [embedLeft, TM2.stepAux]
  | halt => simp [embedLeft, TM2.stepAux]

@[category API, AMS 68]
private lemma stepAux_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (q : TM2.Stmt M₂.Γ M₂.Λ M₂.σ) (vo : Option βΓ) (v₁ : M₁.σ) (v₂ : M₂.σ)
    (scr : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    let r := TM2.stepAux q v₂ S₂
    TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) q) (vo, v₁, v₂) (mkCompStk scr S₁ S₂) =
      ⟨some (r.l.elim .done .right), (vo, v₁, r.var), mkCompStk scr S₁ r.stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih v₂ (Function.update S₂ k (f v₂ :: S₂ k))
  | peek k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
      simp only [embedRight, TM2.stepAux, mkCompStk]
      erw [update_mkCompStk_right]
      exact ih (f v₂ (S₂ k).head?) (Function.update S₂ k (S₂ k).tail)
  | load f q ih =>
      simp only [embedRight, TM2.stepAux]
      exact ih (f v₂) S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedRight, TM2.stepAux]
      cases f v₂
      · exact ih₂ v₂ S₂
      · exact ih₁ v₂ S₂
  | goto f => simp [embedRight, TM2.stepAux]
  | halt => simp [embedRight, TM2.stepAux]

@[category API, AMS 68]
private lemma iterate_step_embedLeft {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₁.Λ, m_host (.left l) = embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l)) :
    ∀ (steps : ℕ) (l : M₁.Λ) (v₁ v₁' : M₁.σ) (S₁ S₁' : ∀ k, List (M₁.Γ k)),
      (flip bind M₁.step)^[steps] (some ⟨some l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.left l), (none, v₁, M₂.initialState),
            mkCompStk [] S₁ (fun _ => [])⟩) =
        some ⟨some .rev1, (none, v₁', M₂.initialState),
          mkCompStk [] S₁' (fun _ => [])⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₁ v₁' S₁ S₁' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v₁ v₁' S₁ S₁' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₁.step)^[steps] (M₁.step ⟨some l, v₁, S₁⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩) = _
      have hMstep : M₁.step ⟨some l, v₁, S₁⟩ = some (TM2.stepAux (M₁.m l) v₁ S₁) := rfl
      have hHstep : TM2.step m_host ⟨some (.left l), (none, v₁, M₂.initialState),
          mkCompStk [] S₁ (fun _ => [])⟩ =
          some (TM2.stepAux (embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l))
            (none, v₁, M₂.initialState) (mkCompStk [] S₁ (fun _ => []))) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedLeft]
      rcases hr : TM2.stepAux (M₁.m l) v₁ S₁ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₁.step)^[steps'] (M₁.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₁.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₁' rs S₁' h

@[category API, AMS 68]
private lemma iterate_step_embedRight {βΓ : Type} {M₁ M₂ : FinTM2}
    (m_host : CompLabel M₁.Λ M₂.Λ →
      TM2.Stmt (CompΓ βΓ M₁ M₂) (CompLabel M₁.Λ M₂.Λ) (Option βΓ × M₁.σ × M₂.σ))
    (hm : ∀ l : M₂.Λ, m_host (.right l) = embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l)) :
    ∀ (steps : ℕ) (l : M₂.Λ) (v₂ v₂' : M₂.σ) (S₂ S₂' : ∀ k, List (M₂.Γ k)),
      (flip bind M₂.step)^[steps] (some ⟨some l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.right l), (none, M₁.initialState, v₂),
            mkCompStk [] (fun _ => []) S₂⟩) =
        some ⟨some .done, (none, M₁.initialState, v₂'),
          mkCompStk [] (fun _ => []) S₂'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v₂ v₂' S₂ S₂' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v₂ v₂' S₂ S₂' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M₂.step)^[steps] (M₂.step ⟨some l, v₂, S₂⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩) = _
      have hMstep : M₂.step ⟨some l, v₂, S₂⟩ = some (TM2.stepAux (M₂.m l) v₂ S₂) := rfl
      have hHstep : TM2.step m_host ⟨some (.right l), (none, M₁.initialState, v₂),
          mkCompStk [] (fun _ => []) S₂⟩ =
          some (TM2.stepAux (embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l))
            (none, M₁.initialState, v₂) (mkCompStk [] (fun _ => []) S₂)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedRight]
      rcases hr : TM2.stepAux (M₂.m l) v₂ S₂ with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M₂.step)^[steps'] (M₂.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M₂.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v₂' rs S₂' h

@[instance_reducible]
private def fintypeCompStack (K₁ K₂ : Type) [Fintype K₁] [Fintype K₂] :
    Fintype (CompStack K₁ K₂) :=
  Fintype.ofEquiv (Unit ⊕ (K₁ ⊕ K₂))
    { toFun := fun
        | .inl () => .scratch
        | .inr (.inl k) => .left k
        | .inr (.inr k) => .right k
      invFun := fun
        | .scratch => .inl ()
        | .left k => .inr (.inl k)
        | .right k => .inr (.inr k)
      left_inv := fun x => by rcases x with ⟨⟩ | (k | k) <;> rfl
      right_inv := fun x => by cases x <;> rfl }

@[instance_reducible]
private def fintypeCompLabel (Λ₁ Λ₂ : Type) [Fintype Λ₁] [Fintype Λ₂] :
    Fintype (CompLabel Λ₁ Λ₂) :=
  Fintype.ofEquiv (Fin 3 ⊕ (Λ₁ ⊕ Λ₂))
    { toFun := fun
        | .inl 0 => .rev1
        | .inl 1 => .rev2
        | .inl 2 => .done
        | .inr (.inl l) => .left l
        | .inr (.inr l) => .right l
      invFun := fun
        | .rev1 => .inl 0
        | .rev2 => .inl 1
        | .done => .inl 2
        | .left l => .inr (.inl l)
        | .right l => .inr (.inr l)
      left_inv := fun x => by
        rcases x with i | (l | l)
        · fin_cases i <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by cases x <;> rfl }

@[category API, AMS 68]
private lemma tm2Comp
    {α β γ αΓ βΓ γΓ : Type} [Inhabited βΓ]
    {eα : α → List αΓ} {eβ : β → List βΓ} {eγ : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  let : Fintype M₁.K := M₁.kFin
  let : Fintype M₂.K := M₂.kFin
  let : Fintype M₁.Λ := M₁.ΛFin
  let : Fintype M₂.Λ := M₂.ΛFin
  let : Fintype M₁.σ := M₁.σFin
  let : Fintype M₂.σ := M₂.σFin
  let : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  let : Fintype (M₂.Γ M₂.k₀) := M₂.Γk₀Fin
  let : Fintype βΓ := Fintype.ofEquiv (M₂.Γ M₂.k₀) h2.inputAlphabet
  let : Fintype (CompStack M₁.K M₂.K) := fintypeCompStack M₁.K M₂.K
  let : Fintype (CompLabel M₁.Λ M₂.Λ) := fintypeCompLabel M₁.Λ M₂.Λ
  let b0 : βΓ := default
  let tm : FinTM2 :=
    { K := CompStack M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      Γ := CompΓ βΓ M₁ M₂
      Λ := CompLabel M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := Option βΓ × M₁.σ × M₂.σ
      initialState := (none, M₁.initialState, M₂.initialState)
      Γk₀Fin := M₁.Γk₀Fin
      m := fun l => match l with
        | .left l₁ => embedLeft (βΓ := βΓ) (M₂ := M₂) (M₁.m l₁)
        | .right l₂ => embedRight (βΓ := βΓ) (M₁ := M₁) (M₂.m l₂)
        | .rev1 =>
            .pop (.left M₁.k₁) (fun s o => (o.map h1.outputAlphabet, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push .scratch (fun s => s.1.getD b0)
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev1)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
        | .rev2 =>
            .pop .scratch (fun s o => (o, s.2.1, s.2.2))
              (.branch (fun s => s.1.isSome)
                (.push (.right M₂.k₀) (fun s => h2.inputAlphabet.invFun (s.1.getD b0))
                  (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .rev2)))
                (.load (fun s => (none, s.2.1, s.2.2)) (.goto fun _ => .right M₂.main)))
        | .done => .halt }
  have hrev1 : ∀ (xs acc : List βΓ),
      EvalsToInTime tm.step
        ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
          mkCompStk acc (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
        (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk (xs.reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (fun _ => []) (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ([].map h1.outputAlphabet.invFun)).stk M₁.k₁ = [] := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_nil, Option.map_none, Option.isSome_none, cond_false, List.tail_nil]
          congr 1
          congr 1
          erw [update_mkCompStk_left]
          congr 1
          funext k
          by_cases hk : k = M₁.k₁
          · subst hk; simp
          · simp [haltList, hk]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk acc (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ =
            some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: acc) (haltList M₁ (xs.map h1.outputAlphabet.invFun)).stk
                (fun _ => [])⟩ := by
          have hhd : (haltList M₁ ((x :: xs).map h1.outputAlphabet.invFun)).stk M₁.k₁ =
              h1.outputAlphabet.invFun x :: xs.map h1.outputAlphabet.invFun := by
            simp [haltList]
          change some (TM2.stepAux (tm.m .rev1) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          rw [hhd]
          simp only [List.head?_cons, Option.map_some, Option.isSome_some,
            cond_true, Option.getD_some, List.tail_cons]
          congr 1
          congr 1
          erw [update_mkCompStk_left, update_mkCompStk_scratch]
          dsimp only [mkCompStk]
          congr 1
          · exact congrArg (· :: acc) (h1.outputAlphabet.right_inv x)
          · funext k
            by_cases hk : k = M₁.k₁
            · subst hk; simp [haltList]
            · simp [haltList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  have hrev2 : ∀ (xs acc : List βΓ),
      EvalsToInTime tm.step
        ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
          mkCompStk xs (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
          mkCompStk [] (fun _ => [])
            (initList M₂ ((xs.reverse ++ acc).map h2.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_nil, Option.isSome_none, cond_false, List.tail_nil]
          congr 1
          congr 1
          erw [update_mkCompStk_scratch]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons x xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk (x :: xs) (fun _ => [])
                (initList M₂ (acc.map h2.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
              mkCompStk xs (fun _ => [])
                (initList M₂ ((x :: acc).map h2.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .rev2) _ _) = _
          dsimp only [tm, TM2.stepAux, mkCompStk, CompΓ]
          simp only [List.head?_cons, Option.isSome_some, cond_true, Option.getD_some,
            List.tail_cons]
          congr 1
          congr 1
          erw [update_mkCompStk_scratch, update_mkCompStk_right]
          dsimp only [mkCompStk]
          congr 1
          funext k
          by_cases hk : k = M₂.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (x :: acc)
        have hrev_eq : xs.reverse ++ x :: acc = (x :: xs).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  let T : Polynomial ℕ :=
    h1.time + Polynomial.C 2 * outputPoly h1 + Polynomial.C 3 + h2.time.comp (outputPoly h1)
  refine ⟨{
    tm := tm
    inputAlphabet := h1.inputAlphabet
    outputAlphabet := h2.outputAlphabet
    time := T
    outputsFun := fun a => by
      let n := (eα a).length
      let y := eβ (f a)
      have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
          ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
              (fun _ => [])⟩ := by
        unfold initList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ =>
            by_cases hk : k₁ = M₁.k₀
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
        | right k₂ => simp [tm, mkCompStk]; rfl
      have hhalt_eq : haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))) =
          ⟨none, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩ := by
        unfold haltList
        congr 1
        funext k
        cases k with
        | scratch => simp [tm, mkCompStk]; rfl
        | left k₁ => simp [tm, mkCompStk]; rfl
        | right k₂ =>
            by_cases hk : k₂ = M₂.k₁
            · subst hk; simp [tm, mkCompStk]; rfl
            · simp [tm, mkCompStk, hk]; rfl
      have hp1_raw := h1.outputsFun a
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
          (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩)
          (h1.time.eval n) := by
        rw [hinit_eq]
        exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
          M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
      have hp2 : EvalsToInTime tm.step
          ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (haltList M₁ (y.map h1.outputAlphabet.invFun)).stk (fun _ => [])⟩
          (some ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩)
          (y.length + 1) := by
        simpa using hrev1 y []
      have hp3 : EvalsToInTime tm.step
          ⟨some .rev2, (none, M₁.initialState, M₂.initialState),
            mkCompStk y.reverse (fun _ => []) (fun _ => [])⟩
          (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩)
          (y.length + 1) := by
        have hinit_nil : (initList M₂ ([].map h2.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h := hrev2 y.reverse []
        rw [hinit_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at h
        exact h
      have hp4_raw := h2.outputsFun (f a)
      have hp4 : EvalsToInTime tm.step
          ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => []) (initList M₂ (y.map h2.inputAlphabet.invFun)).stk⟩
          (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
          (h2.time.eval y.length) :=
        ⟨⟨hp4_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp4_raw.steps
          M₂.main M₂.initialState M₂.initialState _ _ hp4_raw.evals_in_steps⟩, hp4_raw.steps_le_m⟩
      have hp5 : EvalsToInTime tm.step
          ⟨some .done, (none, M₁.initialState, M₂.initialState),
            mkCompStk [] (fun _ => [])
              (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
          (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a))))))
          1 := by
        rw [hhalt_eq]
        exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
      have hchain := ((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
        _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5)
      have hylen : y.length ≤ (outputPoly h1).eval n := output_length_le_outputPoly h1 a
      have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp (outputPoly h1)).eval n := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono h2.time hylen
      have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
          h1.time.eval n))) ≤ T.eval n := by
        simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

end Composition

section BinaryArithmetic

private def evalBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * evalBits bs

@[category API, AMS 68]
private lemma evalBits_encodePosNum :
    ∀ p : PosNum, evalBits (Computability.encodePosNum p) = (p : ℕ)
  | .one => rfl
  | .bit0 p => by
      simp only [Computability.encodePosNum, evalBits, evalBits_encodePosNum p,
        PosNum.cast_bit0, Bool.false_eq_true, ↓reduceIte]
      omega
  | .bit1 p => by
      simp only [Computability.encodePosNum, evalBits, evalBits_encodePosNum p,
        PosNum.cast_bit1, ↓reduceIte]
      omega

@[category API, AMS 68]
private lemma evalBits_encodeNat (n : ℕ) : evalBits (Computability.encodeNat n) = n := by
  unfold Computability.encodeNat
  rcases h : (n : Num) with _ | p
  · have h0 : ((n : Num) : ℕ) = 0 := by rw [h]; rfl
    simpa [Computability.encodeNum, evalBits, Num.to_of_nat] using h0.symm
  · have hp : ((n : Num) : ℕ) = (p : ℕ) := by rw [h]; rfl
    rw [Computability.encodeNum, evalBits_encodePosNum]
    simpa [Num.to_of_nat] using hp.symm

private def canonBits : List Bool → List Bool
  | [] => []
  | b :: bs =>
      match canonBits bs with
      | [] => if b then [true] else []
      | cs => b :: cs

@[category API, AMS 68]
private lemma canonBits_eq_encodeNat_evalBits :
    ∀ bs : List Bool, canonBits bs = Computability.encodeNat (evalBits bs)
  | [] => rfl
  | b :: bs => by
      have ih := canonBits_eq_encodeNat_evalBits bs
      unfold canonBits
      rw [ih]
      unfold Computability.encodeNat
      rcases h : ((evalBits bs : ℕ) : Num) with _ | p
      · have h0 : evalBits bs = 0 := by
          have := congrArg (fun x : Num => (x : ℕ)) h
          simpa [Num.to_of_nat] using this
        cases b
        · simp [Computability.encodeNum, evalBits, h0]
        · simp [Computability.encodeNum, evalBits, h0]; rfl
      · have hp : evalBits bs = (p : ℕ) := by
          have := congrArg (fun x : Num => (x : ℕ)) h
          simpa [Num.to_of_nat] using this
        have hne : Computability.encodePosNum p ≠ [] := Computability.encodePosNum_nonempty p
        rcases hpe : Computability.encodePosNum p with _ | ⟨c, cs⟩
        · exact absurd hpe hne
        · cases b
          · have hcast : (evalBits (false :: bs) : ℕ) = (p.bit0 : ℕ) := by
              simp only [evalBits, hp, PosNum.cast_bit0, Bool.false_eq_true, ↓reduceIte]
              omega
            rw [Computability.encodeNum, hpe, hcast, PosNum.of_to_nat]
            simp [Computability.encodeNum, Computability.encodePosNum, hpe]
          · have hcast : (evalBits (true :: bs) : ℕ) = (p.bit1 : ℕ) := by
              simp only [evalBits, hp, PosNum.cast_bit1, ↓reduceIte]
              omega
            rw [Computability.encodeNum, hpe, hcast, PosNum.of_to_nat]
            simp [Computability.encodeNum, Computability.encodePosNum, hpe]

private def dropFalse : List Bool → List Bool
  | [] => []
  | false :: t => dropFalse t
  | true :: t => true :: t

@[category API, AMS 68]
private lemma dropFalse_append_singleton (r : List Bool) (b : Bool) :
    dropFalse (r ++ [b]) =
      match dropFalse r with
      | [] => if b then [true] else []
      | cs => cs ++ [b] := by
  induction r with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      cases x
      · simpa [dropFalse] using ih
      · simp [dropFalse]

@[category API, AMS 68]
private lemma dropFalse_reverse_reverse :
    ∀ bs : List Bool, (dropFalse bs.reverse).reverse = canonBits bs
  | [] => rfl
  | b :: bs => by
      have ih := dropFalse_reverse_reverse bs
      rw [List.reverse_cons, dropFalse_append_singleton]
      unfold canonBits
      cases hd : dropFalse bs.reverse with
      | nil =>
          rw [hd] at ih
          simp only [List.reverse_nil] at ih
          rw [← ih]
          cases b <;> rfl
      | cons c cs =>
          rw [hd] at ih
          rw [← ih]
          simp

@[category API, AMS 68]
private lemma dropFalse_length_le : ∀ r : List Bool, (dropFalse r).length ≤ r.length
  | [] => le_rfl
  | false :: t => Nat.le_succ_of_le (dropFalse_length_le t)
  | true :: _ => le_rfl

private def addBits : Bool → List Bool → List Bool → List Bool
  | false, [], [] => []
  | true, [], [] => [true]
  | c, a :: as, [] => xor a c :: addBits (a && c) as []
  | c, [], b :: bs => xor b c :: addBits (b && c) [] bs
  | c, a :: as, b :: bs =>
      xor (xor a b) c :: addBits ((a && b) || (c && (a || b))) as bs

@[category API, AMS 68]
private lemma evalBits_addBits (xs : List Bool) :
    ∀ (c : Bool) (ys : List Bool),
      evalBits (addBits c xs ys) = (if c then 1 else 0) + evalBits xs + evalBits ys := by
  induction xs with
  | nil =>
      intro c ys
      induction ys generalizing c with
      | nil => cases c <;> simp [addBits, evalBits]
      | cons b bs ih =>
          cases c <;> cases b <;> simp [addBits, evalBits, ih]
          omega
  | cons a as ih =>
      intro c ys
      cases ys with
      | nil =>
          cases c <;> cases a <;> simp [addBits, evalBits, ih]
          omega
      | cons b bs =>
          cases c <;> cases a <;> cases b <;> simp [addBits, evalBits, ih] <;> omega

@[category API, AMS 68]
private lemma length_addBits_le (xs : List Bool) :
    ∀ (c : Bool) (ys : List Bool),
      (addBits c xs ys).length ≤ max xs.length ys.length + 1 := by
  induction xs with
  | nil =>
      intro c ys
      induction ys generalizing c with
      | nil => cases c <;> simp [addBits]
      | cons b bs ih =>
          have h := ih (b && c)
          simp only [addBits, List.length_cons, List.length_nil] at h ⊢
          omega
  | cons a as ih =>
      intro c ys
      cases ys with
      | nil =>
          have h := ih (a && c) []
          simp only [addBits, List.length_cons, List.length_nil] at h ⊢
          omega
      | cons b bs =>
          have h := ih ((a && b) || (c && (a || b))) bs
          simp only [addBits, List.length_cons] at h ⊢
          omega

private def mulBits : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | false :: ms, rad, acc => mulBits ms (false :: rad) acc
  | true :: ms, rad, acc => mulBits ms (false :: rad) (addBits false acc rad)

@[category API, AMS 68]
private lemma evalBits_mulBits (ms : List Bool) :
    ∀ (rad acc : List Bool),
      evalBits (mulBits ms rad acc) = evalBits acc + evalBits ms * evalBits rad := by
  induction ms with
  | nil => intro rad acc; simp [mulBits, evalBits]
  | cons b ms ih =>
      intro rad acc
      cases b
      · rw [mulBits, ih]
        simp only [evalBits, Bool.false_eq_true, ↓reduceIte]
        ring
      · rw [mulBits, ih, evalBits_addBits]
        simp only [evalBits, Bool.false_eq_true, ↓reduceIte]
        ring

@[category API, AMS 68]
private lemma length_mulBits_le (ms : List Bool) :
    ∀ (rad acc : List Bool),
      (mulBits ms rad acc).length ≤ max acc.length rad.length + ms.length := by
  induction ms with
  | nil => intro rad acc; simp [mulBits]
  | cons b ms ih =>
      intro rad acc
      cases b
      · have h := ih (false :: rad) acc
        simp only [mulBits, List.length_cons] at h ⊢
        omega
      · have h := ih (false :: rad) (addBits false acc rad)
        have ha := length_addBits_le acc false rad
        simp only [mulBits, List.length_cons] at h ⊢
        omega

private def delimitAux : List Bool → List Bool → List Bool
  | [], out => out
  | b :: r, out => delimitAux r (true :: b :: out)

@[category API, AMS 68]
private lemma delimitAux_append_singleton (r : List Bool) (b : Bool) (out : List Bool) :
    delimitAux (r ++ [b]) out = true :: b :: delimitAux r out := by
  induction r generalizing out with
  | nil => rfl
  | cons c r ih =>
      simpa [delimitAux] using ih (true :: c :: out)

@[category API, AMS 68]
private lemma delimitAux_reverse_eq_delimit :
    ∀ u : List Bool, delimitAux u.reverse [false] = delimit u
  | [] => rfl
  | b :: u => by
      rw [List.reverse_cons, delimitAux_append_singleton, delimitAux_reverse_eq_delimit u]
      rfl

end BinaryArithmetic

section SquareMachine

private inductive SqStack
  | inp
  | out
  | prefRev
  | mul
  | rad
  | acc
  | accRev
  | radRev
  deriving DecidableEq

private inductive SqLabel
  | copyDelim
  | dupInp
  | initMul
  | initRad
  | mulLoop
  | addLoop
  | restoreAcc
  | restoreRad
  | clearRad
  | revAcc
  | stripZeros
  | delimitAcc
  | copyPref
  deriving DecidableEq

@[instance_reducible]
private def fintypeSqStack : Fintype SqStack :=
  Fintype.ofEquiv (Fin 8)
    { toFun := fun
        | 0 => .inp
        | 1 => .out
        | 2 => .prefRev
        | 3 => .mul
        | 4 => .rad
        | 5 => .acc
        | 6 => .accRev
        | 7 => .radRev
      invFun := fun
        | .inp => 0
        | .out => 1
        | .prefRev => 2
        | .mul => 3
        | .rad => 4
        | .acc => 5
        | .accRev => 6
        | .radRev => 7
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by cases s <;> rfl }

@[instance_reducible]
private def fintypeSqLabel : Fintype SqLabel :=
  Fintype.ofEquiv (Fin 13)
    { toFun := fun
        | 0 => .copyDelim
        | 1 => .dupInp
        | 2 => .initMul
        | 3 => .initRad
        | 4 => .mulLoop
        | 5 => .addLoop
        | 6 => .restoreAcc
        | 7 => .restoreRad
        | 8 => .clearRad
        | 9 => .revAcc
        | 10 => .stripZeros
        | 11 => .delimitAcc
        | 12 => .copyPref
      invFun := fun
        | .copyDelim => 0
        | .dupInp => 1
        | .initMul => 2
        | .initRad => 3
        | .mulLoop => 4
        | .addLoop => 5
        | .restoreAcc => 6
        | .restoreRad => 7
        | .clearRad => 8
        | .revAcc => 9
        | .stripZeros => 10
        | .delimitAcc => 11
        | .copyPref => 12
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private def mkSqStk (inp out prefRev mul rad acc accRev radRev : List Bool) :
    ∀ _ : SqStack, List Bool
  | .inp => inp
  | .out => out
  | .prefRev => prefRev
  | .mul => mul
  | .rad => rad
  | .acc => acc
  | .accRev => accRev
  | .radRev => radRev

private abbrev SqState := Bool × Option Bool × Option Bool

private def sqM : SqLabel → TM2.Stmt (fun _ : SqStack => Bool) SqLabel SqState
  | .copyDelim =>
      .pop .inp (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.getD false)
          (.push .prefRev (fun _ => true)
            (.pop .inp (fun _ o => (false, o, none))
              (.push .prefRev (fun s => s.2.1.getD false)
                (.load (fun _ => (false, none, none)) (.goto fun _ => .copyDelim)))))
          (.push .prefRev (fun _ => false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .dupInp))))
  | .dupInp =>
      .pop .inp (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .accRev (fun s => s.2.1.getD false)
            (.push .radRev (fun s => s.2.1.getD false)
              (.load (fun _ => (false, none, none)) (.goto fun _ => .dupInp))))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .initMul)))
  | .initMul =>
      .pop .accRev (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .mul (fun s => s.2.1.getD false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .initMul)))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .initRad)))
  | .initRad =>
      .pop .radRev (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .rad (fun s => s.2.1.getD false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .initRad)))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .mulLoop)))
  | .mulLoop =>
      .pop .mul (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.branch (fun s => s.2.1.getD false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .addLoop))
            (.push .rad (fun _ => false)
              (.load (fun _ => (false, none, none)) (.goto fun _ => .mulLoop))))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .clearRad)))
  | .addLoop =>
      .pop .acc (fun s oa => (s.1, oa, none))
        (.pop .rad (fun s ob => (s.1, s.2.1, ob))
          (.branch (fun s => s.2.1.isSome || s.2.2.isSome)
            (.branch (fun s => s.2.2.isSome)
              (.push .radRev (fun s => s.2.2.getD false)
                (.push .accRev (fun s => xor (xor (s.2.1.getD false) (s.2.2.getD false)) s.1)
                  (.load (fun s =>
                      let a := s.2.1.getD false
                      let b := s.2.2.getD false
                      ((a && b) || (s.1 && (a || b)), none, none))
                    (.goto fun _ => .addLoop))))
              (.push .accRev (fun s => xor (s.2.1.getD false) s.1)
                (.load (fun s => (s.2.1.getD false && s.1, none, none))
                  (.goto fun _ => .addLoop))))
            (.branch (fun s => s.1)
              (.push .accRev (fun _ => true)
                (.load (fun _ => (false, none, none)) (.goto fun _ => .restoreAcc)))
              (.load (fun _ => (false, none, none)) (.goto fun _ => .restoreAcc)))))
  | .restoreAcc =>
      .pop .accRev (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .acc (fun s => s.2.1.getD false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .restoreAcc)))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .restoreRad)))
  | .restoreRad =>
      .pop .radRev (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .rad (fun s => s.2.1.getD false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .restoreRad)))
          (.push .rad (fun _ => false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .mulLoop))))
  | .clearRad =>
      .pop .rad (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.load (fun _ => (false, none, none)) (.goto fun _ => .clearRad))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .revAcc)))
  | .revAcc =>
      .pop .acc (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .accRev (fun s => s.2.1.getD false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .revAcc)))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .stripZeros)))
  | .stripZeros =>
      .pop .accRev (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.branch (fun s => s.2.1.getD false)
            (.push .accRev (fun _ => true)
              (.push .out (fun _ => false)
                (.load (fun _ => (false, none, none)) (.goto fun _ => .delimitAcc))))
            (.load (fun _ => (false, none, none)) (.goto fun _ => .stripZeros)))
          (.push .out (fun _ => false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .delimitAcc))))
  | .delimitAcc =>
      .pop .accRev (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .out (fun s => s.2.1.getD false)
            (.push .out (fun _ => true)
              (.load (fun _ => (false, none, none)) (.goto fun _ => .delimitAcc))))
          (.load (fun _ => (false, none, none)) (.goto fun _ => .copyPref)))
  | .copyPref =>
      .pop .prefRev (fun _ o => (false, o, none))
        (.branch (fun s => s.2.1.isSome)
          (.push .out (fun s => s.2.1.getD false)
            (.load (fun _ => (false, none, none)) (.goto fun _ => .copyPref)))
          (.load (fun _ => (false, none, none)) .halt))

private def sqFinTM2 : FinTM2 :=
  letI : Fintype SqStack := fintypeSqStack
  letI : Fintype SqLabel := fintypeSqLabel
  { K := SqStack
    k₀ := .inp
    k₁ := .out
    Γ := fun _ => Bool
    Λ := SqLabel
    main := .copyDelim
    σ := SqState
    initialState := (false, none, none)
    Γk₀Fin := inferInstance
    m := sqM }

@[category API, AMS 68]
private lemma sqFinTM2_step_eq (l : SqLabel) (v : SqState) (S : ∀ _ : SqStack, List Bool) :
    sqFinTM2.step ⟨some l, v, S⟩ = some (TM2.stepAux (sqM l) v S) := rfl

private noncomputable def eval_copyDelim :
    ∀ (u rest p : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .copyDelim, (false, none, none), mkSqStk (delimit u ++ rest) [] p [] [] [] [] []⟩
        (some ⟨some .dupInp, (false, none, none),
          mkSqStk rest [] ((delimit u).reverse ++ p) [] [] [] [] []⟩)
        (u.length + 1)
  | [], rest, p => by
      have hstep : sqFinTM2.step
          ⟨some .copyDelim, (false, none, none), mkSqStk (delimit [] ++ rest) [] p [] [] [] [] []⟩ =
          some ⟨some .dupInp, (false, none, none),
            mkSqStk rest [] ((delimit []).reverse ++ p) [] [] [] [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, delimit, List.singleton_append,
          List.head?_cons, List.tail_cons, Option.getD_some, cond_false, List.reverse_cons,
          List.reverse_nil, List.nil_append]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: u, rest, p => by
      have hstep : sqFinTM2.step
          ⟨some .copyDelim, (false, none, none),
            mkSqStk (delimit (b :: u) ++ rest) [] p [] [] [] [] []⟩ =
          some ⟨some .copyDelim, (false, none, none),
            mkSqStk (delimit u ++ rest) [] (b :: true :: p) [] [] [] [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, delimit, List.cons_append,
          List.head?_cons, List.tail_cons, Option.getD_some, cond_true]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_copyDelim u rest (b :: true :: p)
      have heq : (delimit u).reverse ++ b :: true :: p = (delimit (b :: u)).reverse ++ p := by
        simp [delimit, List.append_assoc]
      rw [heq] at hrest
      exact evalsToInTime_step hstep hrest

private noncomputable def eval_dupInp :
    ∀ (xs p ar rr : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .dupInp, (false, none, none), mkSqStk xs [] p [] [] [] ar rr⟩
        (some ⟨some .initMul, (false, none, none),
          mkSqStk [] [] p [] [] [] (xs.reverse ++ ar) (xs.reverse ++ rr)⟩)
        (xs.length + 1)
  | [], p, ar, rr => by
      have hstep : sqFinTM2.step
          ⟨some .dupInp, (false, none, none), mkSqStk [] [] p [] [] [] ar rr⟩ =
          some ⟨some .initMul, (false, none, none), mkSqStk [] [] p [] [] [] ar rr⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, p, ar, rr => by
      have hstep : sqFinTM2.step
          ⟨some .dupInp, (false, none, none), mkSqStk (x :: xs) [] p [] [] [] ar rr⟩ =
          some ⟨some .dupInp, (false, none, none), mkSqStk xs [] p [] [] [] (x :: ar) (x :: rr)⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_dupInp xs p (x :: ar) (x :: rr)
      have h1 : xs.reverse ++ x :: ar = (x :: xs).reverse ++ ar := by simp
      have h2 : xs.reverse ++ x :: rr = (x :: xs).reverse ++ rr := by simp
      rw [h1, h2] at hrest
      exact evalsToInTime_step hstep hrest

private noncomputable def eval_initMul :
    ∀ (ar p m rr : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .initMul, (false, none, none), mkSqStk [] [] p m [] [] ar rr⟩
        (some ⟨some .initRad, (false, none, none), mkSqStk [] [] p (ar.reverse ++ m) [] [] [] rr⟩)
        (ar.length + 1)
  | [], p, m, rr => by
      have hstep : sqFinTM2.step
          ⟨some .initMul, (false, none, none), mkSqStk [] [] p m [] [] [] rr⟩ =
          some ⟨some .initRad, (false, none, none), mkSqStk [] [] p m [] [] [] rr⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, p, m, rr => by
      have hstep : sqFinTM2.step
          ⟨some .initMul, (false, none, none), mkSqStk [] [] p m [] [] (x :: xs) rr⟩ =
          some ⟨some .initMul, (false, none, none), mkSqStk [] [] p (x :: m) [] [] xs rr⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_initMul xs p (x :: m) rr
      have h1 : xs.reverse ++ x :: m = (x :: xs).reverse ++ m := by simp
      rw [h1] at hrest
      exact evalsToInTime_step hstep hrest

private noncomputable def eval_initRad :
    ∀ (rr p m r : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .initRad, (false, none, none), mkSqStk [] [] p m r [] [] rr⟩
        (some ⟨some .mulLoop, (false, none, none), mkSqStk [] [] p m (rr.reverse ++ r) [] [] []⟩)
        (rr.length + 1)
  | [], p, m, r => by
      have hstep : sqFinTM2.step
          ⟨some .initRad, (false, none, none), mkSqStk [] [] p m r [] [] []⟩ =
          some ⟨some .mulLoop, (false, none, none), mkSqStk [] [] p m r [] [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, p, m, r => by
      have hstep : sqFinTM2.step
          ⟨some .initRad, (false, none, none), mkSqStk [] [] p m r [] [] (x :: xs)⟩ =
          some ⟨some .initRad, (false, none, none), mkSqStk [] [] p m (x :: r) [] [] xs⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_initRad xs p m (x :: r)
      have h1 : xs.reverse ++ x :: r = (x :: xs).reverse ++ r := by simp
      rw [h1] at hrest
      exact evalsToInTime_step hstep hrest

@[category API, AMS 68]
private lemma rad_ne_acc : SqStack.rad ≠ SqStack.acc := by decide

private noncomputable def eval_addLoop (xs : List Bool) :
    ∀ (ys : List Bool) (c : Bool) (p m ar rr : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .addLoop, (c, none, none), mkSqStk [] [] p m ys xs ar rr⟩
        (some ⟨some .restoreAcc, (false, none, none),
          mkSqStk [] [] p m [] [] ((addBits c xs ys).reverse ++ ar) (ys.reverse ++ rr)⟩)
        (max xs.length ys.length + 1) := by
  induction xs with
  | nil =>
      intro ys
      induction ys with
      | nil =>
          intro c p m ar rr
          cases c
          · have hstep : sqFinTM2.step
                ⟨some .addLoop, (false, none, none), mkSqStk [] [] p m [] [] ar rr⟩ =
                some ⟨some .restoreAcc, (false, none, none),
                  mkSqStk [] [] p m [] [] ((addBits false [] []).reverse ++ ar) ([] ++ rr)⟩ := by
              rw [sqFinTM2_step_eq]
              simp only [sqM, TM2.stepAux, Function.update_of_ne rad_ne_acc, mkSqStk,
                List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_self, cond_false,
                addBits, List.reverse_nil, List.nil_append]
              congr 1; congr 1; funext k; cases k <;> rfl
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
          · have hstep : sqFinTM2.step
                ⟨some .addLoop, (true, none, none), mkSqStk [] [] p m [] [] ar rr⟩ =
                some ⟨some .restoreAcc, (false, none, none),
                  mkSqStk [] [] p m [] [] ((addBits true [] []).reverse ++ ar) ([] ++ rr)⟩ := by
              rw [sqFinTM2_step_eq]
              simp only [sqM, TM2.stepAux, Function.update_of_ne rad_ne_acc, mkSqStk,
                List.head?_nil, List.tail_nil, Option.isSome_none, Bool.or_self, cond_false,
                cond_true, addBits, List.reverse_cons, List.reverse_nil, List.nil_append,
                List.singleton_append]
              congr 1; congr 1; funext k; cases k <;> rfl
            exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
      | cons b bs ih =>
          intro c p m ar rr
          have hstep : sqFinTM2.step
              ⟨some .addLoop, (c, none, none), mkSqStk [] [] p m (b :: bs) [] ar rr⟩ =
              some ⟨some .addLoop, (b && c, none, none),
                mkSqStk [] [] p m bs [] (xor b c :: ar) (b :: rr)⟩ := by
            rw [sqFinTM2_step_eq]
            cases c <;> cases b <;>
              (simp only [sqM, TM2.stepAux, Function.update_of_ne rad_ne_acc, mkSqStk,
                List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
                Option.isSome_none, Option.isSome_some, cond_true,
                Option.getD_none, Option.getD_some,
                Bool.xor_false, Bool.xor_true,
                Bool.and_false, Bool.and_true,
                Bool.or_false, Bool.or_true];
               congr 1; congr 1; funext k; cases k <;> rfl)
          have hrest := ih (b && c) p m (xor b c :: ar) (b :: rr)
          have h1 : (addBits (b && c) [] bs).reverse ++ xor b c :: ar =
              (addBits c [] (b :: bs)).reverse ++ ar := by
            simp [addBits]
          have h2 : bs.reverse ++ b :: rr = (b :: bs).reverse ++ rr := by simp
          rw [h1, h2] at hrest
          exact evalsToInTime_mono (evalsToInTime_step hstep hrest) (by simp)
  | cons a as ih =>
      intro ys c p m ar rr
      cases ys with
      | nil =>
          have hstep : sqFinTM2.step
              ⟨some .addLoop, (c, none, none), mkSqStk [] [] p m [] (a :: as) ar rr⟩ =
              some ⟨some .addLoop, (a && c, none, none),
                mkSqStk [] [] p m [] as (xor a c :: ar) rr⟩ := by
            rw [sqFinTM2_step_eq]
            cases c <;> cases a <;>
              (simp only [sqM, TM2.stepAux, Function.update_of_ne rad_ne_acc, mkSqStk,
                List.head?_nil, List.tail_nil, List.head?_cons, List.tail_cons,
                Option.isSome_none, Option.isSome_some, Bool.true_or, cond_true, cond_false,
                Option.getD_some,
                Bool.xor_false, Bool.false_xor, Bool.xor_true, Bool.true_xor,
                Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and];
               congr 1; congr 1; funext k; cases k <;> rfl)
          have hrest := ih [] (a && c) p m (xor a c :: ar) rr
          have h1 : (addBits (a && c) as []).reverse ++ xor a c :: ar =
              (addBits c (a :: as) []).reverse ++ ar := by
            simp [addBits]
          rw [h1] at hrest
          exact evalsToInTime_mono (evalsToInTime_step hstep hrest) (by simp)
      | cons b bs =>
          have hstep : sqFinTM2.step
              ⟨some .addLoop, (c, none, none), mkSqStk [] [] p m (b :: bs) (a :: as) ar rr⟩ =
              some ⟨some .addLoop, ((a && b) || (c && (a || b)), none, none),
                mkSqStk [] [] p m bs as (xor (xor a b) c :: ar) (b :: rr)⟩ := by
            rw [sqFinTM2_step_eq]
            cases c <;> cases a <;> cases b <;>
              (simp only [sqM, TM2.stepAux, Function.update_of_ne rad_ne_acc, mkSqStk,
                List.head?_cons, List.tail_cons, Option.isSome_some, Bool.or_self, cond_true,
                Option.getD_some,
                Bool.xor_false, Bool.xor_true,
                Bool.and_false, Bool.and_true,
                Bool.or_false, Bool.or_true];
               congr 1; congr 1; funext k; cases k <;> rfl)
          have hrest := ih bs ((a && b) || (c && (a || b))) p m
            (xor (xor a b) c :: ar) (b :: rr)
          have h1 : (addBits ((a && b) || (c && (a || b))) as bs).reverse ++
              xor (xor a b) c :: ar =
              (addBits c (a :: as) (b :: bs)).reverse ++ ar := by
            simp [addBits]
          have h2 : bs.reverse ++ b :: rr = (b :: bs).reverse ++ rr := by simp
          rw [h1, h2] at hrest
          refine evalsToInTime_mono (evalsToInTime_step hstep hrest) ?_
          simp only [List.length_cons]
          omega

private noncomputable def eval_restoreAcc :
    ∀ (ar p m a rr : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .restoreAcc, (false, none, none), mkSqStk [] [] p m [] a ar rr⟩
        (some ⟨some .restoreRad, (false, none, none),
          mkSqStk [] [] p m [] (ar.reverse ++ a) [] rr⟩)
        (ar.length + 1)
  | [], p, m, a, rr => by
      have hstep : sqFinTM2.step
          ⟨some .restoreAcc, (false, none, none), mkSqStk [] [] p m [] a [] rr⟩ =
          some ⟨some .restoreRad, (false, none, none), mkSqStk [] [] p m [] a [] rr⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, p, m, a, rr => by
      have hstep : sqFinTM2.step
          ⟨some .restoreAcc, (false, none, none), mkSqStk [] [] p m [] a (x :: xs) rr⟩ =
          some ⟨some .restoreAcc, (false, none, none), mkSqStk [] [] p m [] (x :: a) xs rr⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_restoreAcc xs p m (x :: a) rr
      have h1 : xs.reverse ++ x :: a = (x :: xs).reverse ++ a := by simp
      rw [h1] at hrest
      exact evalsToInTime_step hstep hrest

private noncomputable def eval_restoreRad :
    ∀ (rr p m r a : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .restoreRad, (false, none, none), mkSqStk [] [] p m r a [] rr⟩
        (some ⟨some .mulLoop, (false, none, none),
          mkSqStk [] [] p m (false :: (rr.reverse ++ r)) a [] []⟩)
        (rr.length + 1)
  | [], p, m, r, a => by
      have hstep : sqFinTM2.step
          ⟨some .restoreRad, (false, none, none), mkSqStk [] [] p m r a [] []⟩ =
          some ⟨some .mulLoop, (false, none, none), mkSqStk [] [] p m (false :: r) a [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, p, m, r, a => by
      have hstep : sqFinTM2.step
          ⟨some .restoreRad, (false, none, none), mkSqStk [] [] p m r a [] (x :: xs)⟩ =
          some ⟨some .restoreRad, (false, none, none), mkSqStk [] [] p m (x :: r) a [] xs⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_restoreRad xs p m (x :: r) a
      have h1 : xs.reverse ++ x :: r = (x :: xs).reverse ++ r := by simp
      rw [h1] at hrest
      exact evalsToInTime_step hstep hrest

private noncomputable def eval_mulLoop (ms : List Bool) :
    ∀ (p rad acc : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .mulLoop, (false, none, none), mkSqStk [] [] p ms rad acc [] []⟩
        (some ⟨some .clearRad, (false, none, none),
          mkSqStk [] [] p [] (List.replicate ms.length false ++ rad) (mulBits ms rad acc) [] []⟩)
        ((ms.length + 1) * (4 * (max acc.length rad.length + ms.length) + 10)) := by
  induction ms with
  | nil =>
      intro p rad acc
      have hstep : sqFinTM2.step
          ⟨some .mulLoop, (false, none, none), mkSqStk [] [] p [] rad acc [] []⟩ =
          some ⟨some .clearRad, (false, none, none), mkSqStk [] [] p [] rad acc [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      refine evalsToInTime_mono (evalsToInTime_step hstep (EvalsToInTime.refl _ _)) ?_
      simp
  | cons b ms ih =>
      intro p rad acc
      cases b
      · have hstep : sqFinTM2.step
            ⟨some .mulLoop, (false, none, none), mkSqStk [] [] p (false :: ms) rad acc [] []⟩ =
            some ⟨some .mulLoop, (false, none, none),
              mkSqStk [] [] p ms (false :: rad) acc [] []⟩ := by
          rw [sqFinTM2_step_eq]
          simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, cond_false]
          congr 1; congr 1; funext k; cases k <;> rfl
        have hrest := ih p (false :: rad) acc
        have hrep : List.replicate ms.length false ++ (false :: rad) =
            List.replicate (ms.length + 1) false ++ rad := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep] at hrest
        refine evalsToInTime_mono (evalsToInTime_step hstep hrest) ?_
        have hmul := Nat.mul_le_mul_left (ms.length + 1)
          (show 4 * (max acc.length (rad.length + 1) + ms.length) + 10 ≤
            4 * (max acc.length rad.length + (ms.length + 1)) + 10 by omega)
        have hsplit : (ms.length + 1 + 1) * (4 * (max acc.length rad.length + (ms.length + 1)) + 10) =
            (ms.length + 1) * (4 * (max acc.length rad.length + (ms.length + 1)) + 10) +
              (4 * (max acc.length rad.length + (ms.length + 1)) + 10) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp only [List.length_cons]
        omega
      · have hstep : sqFinTM2.step
            ⟨some .mulLoop, (false, none, none), mkSqStk [] [] p (true :: ms) rad acc [] []⟩ =
            some ⟨some .addLoop, (false, none, none), mkSqStk [] [] p ms rad acc [] []⟩ := by
          rw [sqFinTM2_step_eq]
          simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some]
          congr 1; congr 1; funext k; cases k <;> rfl
        have hadd := eval_addLoop acc rad false p ms [] []
        simp only [List.append_nil] at hadd
        have hresA := eval_restoreAcc (addBits false acc rad).reverse p ms [] rad.reverse
        rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hresA
        have hresR := eval_restoreRad rad.reverse p ms [] (addBits false acc rad)
        rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hresR
        have hrest := ih p (false :: rad) (addBits false acc rad)
        have hrep : List.replicate ms.length false ++ (false :: rad) =
            List.replicate (ms.length + 1) false ++ rad := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
        rw [hrep] at hrest
        have hcomb := (((evalsToInTime_step hstep hadd).trans _ _ _ _ _ _ hresA).trans
          _ _ _ _ _ _ hresR).trans _ _ _ _ _ _ hrest
        refine evalsToInTime_mono hcomb ?_
        have halen := length_addBits_le acc false rad
        have hmul := Nat.mul_le_mul_left (ms.length + 1)
          (show 4 * (max (addBits false acc rad).length (rad.length + 1) + ms.length) + 10 ≤
            4 * (max acc.length rad.length + (ms.length + 1)) + 10 by omega)
        have hsplit : (ms.length + 1 + 1) * (4 * (max acc.length rad.length + (ms.length + 1)) + 10) =
            (ms.length + 1) * (4 * (max acc.length rad.length + (ms.length + 1)) + 10) +
              (4 * (max acc.length rad.length + (ms.length + 1)) + 10) := by
          rw [Nat.add_mul, Nat.one_mul]
        have hrle : rad.length ≤ max acc.length rad.length := le_max_right _ _
        simp only [List.length_cons]
        omega

private noncomputable def eval_clearRad :
    ∀ (r p a : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .clearRad, (false, none, none), mkSqStk [] [] p [] r a [] []⟩
        (some ⟨some .revAcc, (false, none, none), mkSqStk [] [] p [] [] a [] []⟩)
        (r.length + 1)
  | [], p, a => by
      have hstep : sqFinTM2.step
          ⟨some .clearRad, (false, none, none), mkSqStk [] [] p [] [] a [] []⟩ =
          some ⟨some .revAcc, (false, none, none), mkSqStk [] [] p [] [] a [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, p, a => by
      have hstep : sqFinTM2.step
          ⟨some .clearRad, (false, none, none), mkSqStk [] [] p [] (x :: xs) a [] []⟩ =
          some ⟨some .clearRad, (false, none, none), mkSqStk [] [] p [] xs a [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (eval_clearRad xs p a)

private noncomputable def eval_revAcc :
    ∀ (a p ar : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .revAcc, (false, none, none), mkSqStk [] [] p [] [] a ar []⟩
        (some ⟨some .stripZeros, (false, none, none),
          mkSqStk [] [] p [] [] [] (a.reverse ++ ar) []⟩)
        (a.length + 1)
  | [], p, ar => by
      have hstep : sqFinTM2.step
          ⟨some .revAcc, (false, none, none), mkSqStk [] [] p [] [] [] ar []⟩ =
          some ⟨some .stripZeros, (false, none, none), mkSqStk [] [] p [] [] [] ar []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | x :: xs, p, ar => by
      have hstep : sqFinTM2.step
          ⟨some .revAcc, (false, none, none), mkSqStk [] [] p [] [] (x :: xs) ar []⟩ =
          some ⟨some .revAcc, (false, none, none), mkSqStk [] [] p [] [] xs (x :: ar) []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_revAcc xs p (x :: ar)
      have h1 : xs.reverse ++ x :: ar = (x :: xs).reverse ++ ar := by simp
      rw [h1] at hrest
      exact evalsToInTime_step hstep hrest

private noncomputable def eval_stripZeros :
    ∀ (ar p : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .stripZeros, (false, none, none), mkSqStk [] [] p [] [] [] ar []⟩
        (some ⟨some .delimitAcc, (false, none, none),
          mkSqStk [] [false] p [] [] [] (dropFalse ar) []⟩)
        (ar.length + 1)
  | [], p => by
      have hstep : sqFinTM2.step
          ⟨some .stripZeros, (false, none, none), mkSqStk [] [] p [] [] [] [] []⟩ =
          some ⟨some .delimitAcc, (false, none, none),
            mkSqStk [] [false] p [] [] [] (dropFalse []) []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, dropFalse]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | false :: xs, p => by
      have hstep : sqFinTM2.step
          ⟨some .stripZeros, (false, none, none), mkSqStk [] [] p [] [] [] (false :: xs) []⟩ =
          some ⟨some .stripZeros, (false, none, none), mkSqStk [] [] p [] [] [] xs []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (eval_stripZeros xs p)
  | true :: xs, p => by
      have hstep : sqFinTM2.step
          ⟨some .stripZeros, (false, none, none), mkSqStk [] [] p [] [] [] (true :: xs) []⟩ =
          some ⟨some .delimitAcc, (false, none, none),
            mkSqStk [] [false] p [] [] [] (dropFalse (true :: xs)) []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some, dropFalse]
        congr 1; congr 1; funext k; cases k <;> rfl
      refine evalsToInTime_mono (evalsToInTime_step hstep (EvalsToInTime.refl _ _)) ?_
      simp

private noncomputable def eval_delimitAcc :
    ∀ (ar p out : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .delimitAcc, (false, none, none), mkSqStk [] out p [] [] [] ar []⟩
        (some ⟨some .copyPref, (false, none, none),
          mkSqStk [] (delimitAux ar out) p [] [] [] [] []⟩)
        (ar.length + 1)
  | [], p, out => by
      have hstep : sqFinTM2.step
          ⟨some .delimitAcc, (false, none, none), mkSqStk [] out p [] [] [] [] []⟩ =
          some ⟨some .copyPref, (false, none, none),
            mkSqStk [] (delimitAux [] out) p [] [] [] [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false, delimitAux]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: xs, p, out => by
      have hstep : sqFinTM2.step
          ⟨some .delimitAcc, (false, none, none), mkSqStk [] out p [] [] [] (b :: xs) []⟩ =
          some ⟨some .delimitAcc, (false, none, none),
            mkSqStk [] (true :: b :: out) p [] [] [] xs []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (eval_delimitAcc xs p (true :: b :: out))

private noncomputable def eval_copyPref :
    ∀ (p out : List Bool),
      EvalsToInTime sqFinTM2.step
        ⟨some .copyPref, (false, none, none), mkSqStk [] out p [] [] [] [] []⟩
        (some ⟨none, (false, none, none), mkSqStk [] (p.reverse ++ out) [] [] [] [] [] []⟩)
        (p.length + 1)
  | [], out => by
      have hstep : sqFinTM2.step
          ⟨some .copyPref, (false, none, none), mkSqStk [] out [] [] [] [] [] []⟩ =
          some ⟨none, (false, none, none), mkSqStk [] out [] [] [] [] [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        congr 1; congr 1; funext k; cases k <;> rfl
      exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
  | b :: p, out => by
      have hstep : sqFinTM2.step
          ⟨some .copyPref, (false, none, none), mkSqStk [] out (b :: p) [] [] [] [] []⟩ =
          some ⟨some .copyPref, (false, none, none), mkSqStk [] (b :: out) p [] [] [] [] []⟩ := by
        rw [sqFinTM2_step_eq]
        simp only [sqM, TM2.stepAux, mkSqStk, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        congr 1; congr 1; funext k; cases k <;> rfl
      have hrest := eval_copyPref p (b :: out)
      have h1 : p.reverse ++ b :: out = (b :: p).reverse ++ out := by simp
      rw [h1] at hrest
      exact evalsToInTime_step hstep hrest

@[category API, AMS 68]
private lemma bitEncode_pair_singleton (l : List ℕ) (m : ℕ) :
    bitEncode (l, [m]) = delimit (bitEncode l) ++ delimit (Computability.encodeNat m) := by
  change delimit (bitEncode l) ++ ((List.map delimit (List.map bitEncode [m])).flatten) = _
  simp [bitEncode]
  rfl

private noncomputable def squareMapPoly :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List ℕ × ℕ)).encode
      (BitstringEncoding.toEncoding (α := List ℕ × List ℕ)).encode
      (fun p : List ℕ × ℕ => (p.1, [p.2 * p.2])) where
  tm := sqFinTM2
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + Polynomial.C 30
  outputsFun := fun ⟨l, t⟩ => by
    unfold TM2OutputsInTime
    let u := bitEncode l
    let v := Computability.encodeNat t
    let prod := mulBits v v []
    have hinit : initList sqFinTM2
          (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List ℕ × ℕ)).encode (l, t))) =
        ⟨some .copyDelim, (false, none, none), mkSqStk (delimit u ++ v) [] [] [] [] [] [] []⟩ := by
      unfold initList
      congr 1
      funext k
      split_ifs with hk
      · cases hk
        change List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List ℕ × ℕ)).encode (l, t)) = _
        simp [sqFinTM2, mkSqStk]
        rfl
      · cases k
        · exact absurd rfl hk
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
    have hprod_val : evalBits prod = t * t := by
      dsimp only [prod]
      rw [evalBits_mulBits, evalBits, zero_add, evalBits_encodeNat]
    have hcanon : (dropFalse prod.reverse).reverse = Computability.encodeNat (t * t) := by
      rw [dropFalse_reverse_reverse, canonBits_eq_encodeNat_evalBits, hprod_val]
    have hdrop : dropFalse prod.reverse = (Computability.encodeNat (t * t)).reverse := by
      rw [← hcanon, List.reverse_reverse]
    have hhalt : haltList sqFinTM2
          (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List ℕ × List ℕ)).encode (l, [t * t]))) =
        ⟨none, (false, none, none),
          mkSqStk [] (delimit u ++ delimit (Computability.encodeNat (t * t)))
            [] [] [] [] [] []⟩ := by
      unfold haltList
      congr 1
      funext k
      split_ifs with hk
      · cases hk
        change List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List ℕ × List ℕ)).encode (l, [t * t])) = _
        simp [sqFinTM2, mkSqStk]
        exact bitEncode_pair_singleton l (t * t)
      · cases k
        · rfl
        · exact absurd rfl hk
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
    have hp1 := eval_copyDelim u v []
    rw [List.append_nil] at hp1
    have hp2 := eval_dupInp v (delimit u).reverse [] []
    simp only [List.append_nil] at hp2
    have hp3 := eval_initMul v.reverse (delimit u).reverse [] v.reverse
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp3
    have hp4 := eval_initRad v.reverse (delimit u).reverse v []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp4
    have hp5 := eval_mulLoop v (delimit u).reverse v []
    have hp6 := eval_clearRad (List.replicate v.length false ++ v) (delimit u).reverse prod
    have hp7 := eval_revAcc prod (delimit u).reverse []
    rw [List.append_nil] at hp7
    have hp8 := eval_stripZeros prod.reverse (delimit u).reverse
    rw [List.length_reverse, hdrop] at hp8
    have hp9 := eval_delimitAcc (dropFalse prod.reverse) (delimit u).reverse [false]
    rw [hdrop, delimitAux_reverse_eq_delimit, List.length_reverse] at hp9
    have hp10 := eval_copyPref (delimit u).reverse (delimit (Computability.encodeNat (t * t)))
    rw [List.reverse_reverse, List.length_reverse] at hp10
    have hchain := (((((((((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans
      _ _ _ _ _ _ hp4).trans _ _ _ _ _ _ hp5).trans _ _ _ _ _ _ hp6).trans
      _ _ _ _ _ _ hp7).trans _ _ _ _ _ _ hp8).trans _ _ _ _ _ _ hp9).trans
      _ _ _ _ _ _ hp10)
    change EvalsToInTime sqFinTM2.step
      (initList sqFinTM2 (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := List ℕ × ℕ)).encode (l, t))))
      (some (haltList sqFinTM2 (List.map (Equiv.refl Bool).invFun
        ((BitstringEncoding.toEncoding (α := List ℕ × List ℕ)).encode (l, [t * t])))))
      _
    rw [hinit, hhalt]
    refine evalsToInTime_mono hchain ?_
    let N := ((BitstringEncoding.toEncoding (α := List ℕ × ℕ)).encode (l, t)).length
    have hN : N = (delimit u).length + v.length := by
      change (delimit u ++ v).length = _
      exact List.length_append
    have hu_le : u.length ≤ N := by
      have hd := length_delimit u
      omega
    have hv_le : v.length ≤ N := by omega
    have hdu_le : (delimit u).length ≤ N := by omega
    have hprod_le : prod.length ≤ 2 * v.length := by
      dsimp only [prod]
      have h1 := length_mulBits_le v v []
      simp only [List.length_nil, Nat.zero_max] at h1
      omega
    have hsq_le : (Computability.encodeNat (t * t)).length ≤ prod.length := by
      have h1 := dropFalse_length_le prod.reverse
      rw [hdrop, List.length_reverse, List.length_reverse] at h1
      exact h1
    have hrep_len : (List.replicate v.length false ++ v).length = 2 * v.length := by
      simp [List.length_append, List.length_replicate]; omega
    rw [hrep_len]
    have hmax0 : max ([] : List Bool).length v.length = v.length := by simp
    rw [hmax0]
    change _ ≤ (Polynomial.C 12 * Polynomial.X ^ 2 + Polynomial.C 40 * Polynomial.X + Polynomial.C 30).eval N
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    nlinarith

end SquareMachine

end TwoSidedReductionHelpers

/--
The single-sum square-root sum problem reduces in polynomial time to the two-sum version,
since `∑ √aᵢ ≤ t ↔ ∑ √aᵢ ≤ √(t²)`.
-/
@[category textbook, AMS 68]
theorem isPolyTime_squareRootSum_of_twoSided
    (h : IsPolyTime (Function.uncurry squareRootSumTwoSided)) :
    IsPolyTime (Function.uncurry squareRootSum) := by
  have heq : Function.uncurry squareRootSum =
      Function.uncurry squareRootSumTwoSided ∘ fun p : List ℕ × ℕ => (p.1, [p.2 * p.2]) := by
    funext ⟨l, t⟩
    simp [squareRootSum, squareRootSumTwoSided, Real.sqrt_mul_self (Nat.cast_nonneg t)]
  rw [heq]
  obtain ⟨hg⟩ := h
  exact tm2Comp squareMapPoly hg

end PolyTime
