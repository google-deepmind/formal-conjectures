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

public import FormalConjecturesForMathlib.Computability.Complexity
public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reusable `FinTM2` Subroutine Embedding, Composition, and Complexity-Class Closures

This file provides a general subroutine-embedding and composition framework for Mathlib's
multi-stack Turing machines (`Turing.FinTM2` / `Turing.TM2ComputableInPolyTime`), together with
core complexity-class closure and inclusion theorems.

## Main results

* `Turing.FinTM2.embedStmt` & `Turing.FinTM2.evalsToInTime_embed`: Universal subroutine frame
  theorem — any `FinTM2` callee `M` embeds into a host machine (`K_H ⊕ M.K`, `Λ_H ⊕ M.Λ`,
  `σ_H × M.σ`) by rewriting `M`'s `halt` into a jump back to a host continuation label, preserving
  all host stacks and host state verbatim and preserving exact step counts.
* `Turing.TM2ComputableInPolyTime.output_length_le_outputPoly`: Every polynomial-time `FinTM2`
  produces output of length bounded by an explicit polynomial in the input length.
* `Turing.TM2ComputableInPolyTime.comp`: Polynomial-time computable functions are closed under
  composition (discharging Mathlib's `proof_wanted TM2ComputableInPolyTime.comp`).
* `ComplexityTheory.isPolyTime_comp`, `ComplexityTheory.isPolyTime_not`,
  `ComplexityTheory.isPolyTime_fst`, `ComplexityTheory.isPolyTime_snd`: Closure of `IsPolyTime`
  under composition, Boolean negation, and pair projections.
* `ComplexityTheory.coP_eq_P_of_tm2`, `ComplexityTheory.P_subset_NP_of_tm2`,
  `ComplexityTheory.P_subset_BPP_of_tm2`: Machine-checked proofs of `coP = P`, `P ⊆ NP`, and
  `P ⊆ BPP`.
-/

@[expose] public section

open Computability StateTransition Turing

namespace Turing

section Helpers

/-- Monotonicity of polynomial evaluation over `ℕ`. -/
lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ihp ihq
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Advancing a single deterministic step inside `EvalsToInTime`. -/
def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

/-- Weakening the time bound in `EvalsToInTime`. -/
def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

/-- Iterating `flip bind f` on `none` always stays `none`. -/
lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

end Helpers

section OutputLengthBound

/-- Maximum number of `push` instructions executed along any branch of a `TM2.Stmt`. -/
def stmtMaxPushes {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => 1 + stmtMaxPushes q
  | .peek _ _ q => stmtMaxPushes q
  | .pop _ _ q => stmtMaxPushes q
  | .load _ q => stmtMaxPushes q
  | .branch _ q₁ q₂ => max (stmtMaxPushes q₁) (stmtMaxPushes q₂)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length_le {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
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

/-- Uniform per-step push bound of a `FinTM2` across all finitely many labels `tm.Λ`. -/
def FinTM2.maxPushes (tm : FinTM2) : ℕ :=
  letI : Fintype tm.Λ := tm.ΛFin
  Finset.univ.sup fun l : tm.Λ => stmtMaxPushes (tm.m l)

lemma FinTM2.stmtMaxPushes_le_maxPushes (tm : FinTM2) (l : tm.Λ) :
    stmtMaxPushes (tm.m l) ≤ tm.maxPushes := by
  unfold FinTM2.maxPushes
  exact Finset.le_sup (f := fun l : tm.Λ => stmtMaxPushes (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin l)

lemma FinTM2.iterate_step_stk_length_le (tm : FinTM2) (k : tm.K) :
    ∀ (steps : ℕ) (c c' : tm.Cfg),
      (flip bind tm.step)^[steps] (some c) = some c' →
      (c'.stk k).length ≤ (c.stk k).length + steps * tm.maxPushes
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
          have hmax := tm.stmtMaxPushes_le_maxPushes l
          calc (c'.stk k).length
              ≤ ((TM2.stepAux (tm.m l) cv cs).stk k).length + steps * tm.maxPushes := hih
            _ ≤ (cs k).length + stmtMaxPushes (tm.m l) + steps * tm.maxPushes :=
                Nat.add_le_add_right hone _
            _ ≤ (cs k).length + tm.maxPushes + steps * tm.maxPushes :=
                Nat.add_le_add_right (Nat.add_le_add_left hmax _) _
            _ = (cs k).length + (steps + 1) * tm.maxPushes := by
                rw [Nat.succ_mul]; omega

private lemma initList_stk_length_le (tm : FinTM2) (l : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm l).stk k).length ≤ l.length := by
  unfold initList
  dsimp only
  split_ifs with hk
  · cases hk; exact le_rfl
  · exact Nat.zero_le _

/-- Explicit polynomial bounding the encoded output length of a `TM2ComputableInPolyTime`. -/
noncomputable def TM2ComputableInPolyTime.outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) : Polynomial ℕ :=
  Polynomial.X + h.time * Polynomial.C h.tm.maxPushes

/-- Every polynomial-time `FinTM2` produces output of length at most `h.outputPoly.eval |eα a|`. -/
lemma TM2ComputableInPolyTime.output_length_le_outputPoly
    {α β αΓ βΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime eα eβ f) (a : α) :
    (eβ (f a)).length ≤ h.outputPoly.eval (eα a).length := by
  have hout := h.outputsFun a
  have hlen := FinTM2.iterate_step_stk_length_le h.tm h.tm.k₁ hout.steps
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
  have hmul : hout.steps * h.tm.maxPushes ≤ h.time.eval (eα a).length * h.tm.maxPushes :=
    Nat.mul_le_mul_right _ hsteps
  simp only [outputPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]
  omega

end OutputLengthBound

section SubroutineEmbedding

variable {K_H Λ_H σ_H : Type} {Γ_H : K_H → Type}

/-- Combine host stacks `S_H` and callee stacks `S_M` on the sum stack index `K_H ⊕ M.K`. -/
def mkStk {M : FinTM2} (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    ∀ k : K_H ⊕ M.K, List (Sum.elim Γ_H M.Γ k)
  | .inl k => S_H k
  | .inr k => S_M k

lemma update_mkStk_inr [DecidableEq K_H] {M : FinTM2}
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k))
    (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkStk S_H S_M) (Sum.inr k) l =
      mkStk S_H (Function.update S_M k l) := by
  funext x
  cases x with
  | inl k' => simp [mkStk, Function.update]
  | inr k' =>
      by_cases h : k' = k
      · subst h; simp [mkStk, Function.update]
      · simp [mkStk, Function.update, h]

/-- Embed a statement of callee `M : FinTM2` into a host machine with stack index `K_H ⊕ M.K`,
label type `Λ_H ⊕ M.Λ`, and state type `σ_H × M.σ`, redirecting `M`'s `halt` to `Sum.inl (retLabel v_H)`. -/
def FinTM2.embedStmt {M : FinTM2} (retLabel : σ_H → Λ_H) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ)
  | .push k f q => .push (.inr k) (fun s => f s.2) (embedStmt retLabel q)
  | .peek k f q => .peek (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .pop k f q => .pop (.inr k) (fun s o => (s.1, f s.2 o)) (embedStmt retLabel q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedStmt retLabel q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedStmt retLabel q₁) (embedStmt retLabel q₂)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun s => .inl (retLabel s.1))

lemma FinTM2.stepAux_embedStmt [DecidableEq K_H] {M : FinTM2} (retLabel : σ_H → Λ_H)
    (q : TM2.Stmt M.Γ M.Λ M.σ) (v_H : σ_H) (v_M : M.σ)
    (S_H : ∀ k : K_H, List (Γ_H k)) (S_M : ∀ k : M.K, List (M.Γ k)) :
    let r := TM2.stepAux q v_M S_M
    TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel q) (v_H, v_M) (mkStk S_H S_M) =
      ⟨some (r.l.elim (Sum.inl (retLabel v_H)) Sum.inr), (v_H, r.var), mkStk S_H r.stk⟩ := by
  induction q generalizing v_M S_M with
  | push k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih v_M (Function.update S_M k (f v_M :: S_M k))
  | peek k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      exact ih (f v_M (S_M k).head?) S_M
  | pop k f q ih =>
      simp only [embedStmt, TM2.stepAux, mkStk]
      erw [update_mkStk_inr]
      exact ih (f v_M (S_M k).head?) (Function.update S_M k (S_M k).tail)
  | load f q ih =>
      simp only [embedStmt, TM2.stepAux]
      exact ih (f v_M) S_M
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedStmt, TM2.stepAux]
      cases f v_M
      · exact ih₂ v_M S_M
      · exact ih₁ v_M S_M
  | goto f =>
      simp [embedStmt, TM2.stepAux]
  | halt =>
      simp [embedStmt, TM2.stepAux]

/-- **Universal Subroutine Frame Theorem:**
If callee `M` evaluates from `⟨some l, v_M, S_M⟩` to a halting configuration `⟨none, v_M', S_M'⟩`
in `steps` steps, then any host machine agreeing with `embedStmt retLabel (M.m ·)` on `Sum.inr`
evaluates from `⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩` to
`⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩` in the exact same number of steps,
leaving `S_H` and `v_H` completely unchanged. -/
lemma FinTM2.iterate_step_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k)) :
    ∀ (steps : ℕ) (l : M.Λ) (v_M v_M' : M.σ) (S_M S_M' : ∀ k : M.K, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v_M, S_M⟩) = some ⟨none, v_M', S_M'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) =
        some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v_M v_M' S_M S_M' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v_M v_M' S_M S_M' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v_M, S_M⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩) = _
      have hMstep : M.step ⟨some l, v_M, S_M⟩ = some (TM2.stepAux (M.m l) v_M S_M) := rfl
      have hHstep : TM2.step m_host ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩ =
          some (TM2.stepAux (embedStmt (Γ_H := Γ_H) retLabel (M.m l)) (v_H, v_M) (mkStk S_H S_M)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedStmt (Γ_H := Γ_H) retLabel (M.m l) v_H v_M S_H S_M]
      rcases hr : TM2.stepAux (M.m l) v_M S_M with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v_M' rs S_M' h

/-- Bundled `EvalsToInTime` form of the Universal Subroutine Frame Theorem. -/
def FinTM2.evalsToInTime_embed [DecidableEq K_H] {M : FinTM2}
    (retLabel : σ_H → Λ_H)
    (m_host : Λ_H ⊕ M.Λ → TM2.Stmt (Sum.elim Γ_H M.Γ) (Λ_H ⊕ M.Λ) (σ_H × M.σ))
    (hm : ∀ l : M.Λ, m_host (.inr l) = embedStmt (Γ_H := Γ_H) retLabel (M.m l))
    (v_H : σ_H) (S_H : ∀ k : K_H, List (Γ_H k))
    {l : M.Λ} {v_M v_M' : M.σ} {S_M S_M' : ∀ k : M.K, List (M.Γ k)} {t : ℕ}
    (h : EvalsToInTime M.step ⟨some l, v_M, S_M⟩ (some ⟨none, v_M', S_M'⟩) t) :
    EvalsToInTime (TM2.step m_host)
      ⟨some (.inr l), (v_H, v_M), mkStk S_H S_M⟩
      (some ⟨some (.inl (retLabel v_H)), (v_H, v_M'), mkStk S_H S_M'⟩) t where
  steps := h.steps
  evals_in_steps :=
    iterate_step_embed retLabel m_host hm v_H S_H h.steps l v_M v_M' S_M S_M' h.evals_in_steps
  steps_le_m := h.steps_le_m

end SubroutineEmbedding

section Composition

/-- Stack index type for sequentially composing `M₁` and `M₂` with one reversal scratch stack. -/
inductive CompStack (K₁ K₂ : Type)
  | scratch : CompStack K₁ K₂
  | left : K₁ → CompStack K₁ K₂
  | right : K₂ → CompStack K₁ K₂
  deriving DecidableEq

/-- Label type for sequentially composing `M₁` and `M₂`. -/
inductive CompLabel (Λ₁ Λ₂ : Type)
  | rev1 : CompLabel Λ₁ Λ₂
  | rev2 : CompLabel Λ₁ Λ₂
  | done : CompLabel Λ₁ Λ₂
  | left : Λ₁ → CompLabel Λ₁ Λ₂
  | right : Λ₂ → CompLabel Λ₁ Λ₂

/-- Named alphabet family for `CompStack M₁.K M₂.K`. -/
private def CompΓ (βΓ : Type) (M₁ M₂ : FinTM2) : CompStack M₁.K M₂.K → Type
  | .scratch => βΓ
  | .left k₁ => M₁.Γ k₁
  | .right k₂ => M₂.Γ k₂

/-- Embed `M₁` into the `left` side of `CompStack`/`CompLabel`. -/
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

/-- Embed `M₂` into the `right` side of `CompStack`/`CompLabel`. -/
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

private lemma update_mkCompStk_scratch {βΓ : Type} {M₁ M₂ : FinTM2}
    (scr scr' : List βΓ) (S₁ : ∀ k, List (M₁.Γ k)) (S₂ : ∀ k, List (M₂.Γ k)) :
    Function.update (mkCompStk scr S₁ S₂) .scratch scr' = mkCompStk scr' S₁ S₂ := by
  funext x
  cases x <;> (simp [mkCompStk, Function.update]; rfl)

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

/-- **Composition of Polynomial-Time Multi-Stack Turing Machines**
(discharging Mathlib's `proof_wanted TM2ComputableInPolyTime.comp`):
if `f` is computable in polynomial time under `(eα, eβ)` and `g` is computable in polynomial time
under `(eβ, eγ)`, then `g ∘ f` is computable in polynomial time under `(eα, eγ)`. -/
theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ}
    (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by
  let M₁ := h1.tm
  let M₂ := h2.tm
  have : Fintype M₁.K := M₁.kFin
  have : Fintype M₂.K := M₂.kFin
  have : Fintype M₁.Λ := M₁.ΛFin
  have : Fintype M₂.Λ := M₂.ΛFin
  have : Fintype M₁.σ := M₁.σFin
  have : Fintype M₂.σ := M₂.σFin
  have : Fintype (M₁.Γ M₁.k₀) := M₁.Γk₀Fin
  have : Fintype (M₂.Γ M₂.k₀) := M₂.Γk₀Fin
  have : Fintype βΓ := Fintype.ofEquiv (M₂.Γ M₂.k₀) h2.inputAlphabet
  have : Fintype (CompStack M₁.K M₂.K) := fintypeCompStack M₁.K M₂.K
  have : Fintype (CompLabel M₁.Λ M₂.Λ) := fintypeCompLabel M₁.Λ M₂.Λ
  by_cases hβ : Nonempty βΓ
  · obtain ⟨b0⟩ := hβ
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
      h1.time + Polynomial.C 2 * h1.outputPoly + Polynomial.C 3 + h2.time.comp h1.outputPoly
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
        have hylen : y.length ≤ h1.outputPoly.eval n := h1.output_length_le_outputPoly a
        have hh2_mono : h2.time.eval y.length ≤ (h2.time.comp h1.outputPoly).eval n := by
          rw [Polynomial.eval_comp]
          exact poly_eval_mono h2.time hylen
        have hbound : 1 + (h2.time.eval y.length + ((y.length + 1) + ((y.length + 1) +
            h1.time.eval n))) ≤ T.eval n := by
          simp only [T, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          omega
        exact evalsToInTime_mono hchain hbound }⟩
  · have hempty : ∀ b : β, eβ b = [] := fun b => by
      cases h : eβ b with
      | nil => rfl
      | cons x _ => exact absurd ⟨x⟩ hβ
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
          | .rev1 => .goto fun _ => .right M₂.main
          | .rev2 => .halt
          | .done => .halt }
    let T : Polynomial ℕ := h1.time + Polynomial.C (h2.time.eval 0 + 2)
    refine ⟨{
      tm := tm
      inputAlphabet := h1.inputAlphabet
      outputAlphabet := h2.outputAlphabet
      time := T
      outputsFun := fun a => by
        have hy : eβ (f a) = [] := hempty (f a)
        have hinit_eq : initList tm (List.map h1.inputAlphabet.invFun (eα a)) =
            ⟨some (.left M₁.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (initList M₁ (List.map h1.inputAlphabet.invFun (eα a))).stk
                (fun _ => [])⟩ := by
          unfold initList; congr 1; funext k; cases k with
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
          unfold haltList; congr 1; funext k; cases k with
          | scratch => simp [tm, mkCompStk]; rfl
          | left k₁ => simp [tm, mkCompStk]; rfl
          | right k₂ =>
              by_cases hk : k₂ = M₂.k₁
              · subst hk; simp [tm, mkCompStk]; rfl
              · simp [tm, mkCompStk, hk]; rfl
        have hnil1 : (haltList M₁ (List.map h1.outputAlphabet.invFun (eβ (f a)))).stk = fun _ => [] := by
          funext k; unfold haltList; rw [hy]; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have hnil2 : (initList M₂ (List.map h2.inputAlphabet.invFun (eβ (f a)))).stk = fun _ => [] := by
          funext k; unfold initList; rw [hy]; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have hp1_raw := h1.outputsFun a
        have hp1 : EvalsToInTime tm.step
            (initList tm (List.map h1.inputAlphabet.invFun (eα a)))
            (some ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩)
            (h1.time.eval (eα a).length) := by
          rw [hinit_eq, ← hnil1]
          exact ⟨⟨hp1_raw.steps, iterate_step_embedLeft tm.m (fun _ => rfl) hp1_raw.steps
            M₁.main M₁.initialState M₁.initialState _ _ hp1_raw.evals_in_steps⟩, hp1_raw.steps_le_m⟩
        have hp2 : EvalsToInTime tm.step
            ⟨some .rev1, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩
            (some ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩) 1 :=
          evalsToInTime_step rfl (EvalsToInTime.refl _ _)
        have hp3_raw := h2.outputsFun (f a)
        have hp3 : EvalsToInTime tm.step
            ⟨some (.right M₂.main), (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => []) (fun _ => [])⟩
            (some ⟨some .done, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => [])
                (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩)
            (h2.time.eval 0) := by
          rw [← hnil2]
          have hst : hp3_raw.steps ≤ h2.time.eval 0 := by simpa [hy] using hp3_raw.steps_le_m
          exact ⟨⟨hp3_raw.steps, iterate_step_embedRight tm.m (fun _ => rfl) hp3_raw.steps
            M₂.main M₂.initialState M₂.initialState _ _ hp3_raw.evals_in_steps⟩, hst⟩
        have hp4 : EvalsToInTime tm.step
            ⟨some .done, (none, M₁.initialState, M₂.initialState),
              mkCompStk [] (fun _ => [])
                (haltList M₂ (List.map h2.outputAlphabet.invFun (eγ (g (f a))))).stk⟩
            (some (haltList tm (List.map h2.outputAlphabet.invFun (eγ (g (f a)))))) 1 := by
          rw [hhalt_eq]
          exact evalsToInTime_step rfl (EvalsToInTime.refl _ _)
        have hchain := ((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans _ _ _ _ _ _ hp4
        have hbound : 1 + (h2.time.eval 0 + (1 + h1.time.eval (eα a).length)) ≤
            T.eval (eα a).length := by
          simp only [T, Polynomial.eval_add, Polynomial.eval_C]; omega
        exact evalsToInTime_mono hchain hbound }⟩

end Composition

end Turing

namespace ComplexityTheory

open BitstringEncoding

/-- Polynomial-time computable functions (`IsPolyTime`) are closed under composition. -/
theorem isPolyTime_comp {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β} {g : β → γ}
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (g ∘ f) := by
  obtain ⟨m1⟩ := hf
  obtain ⟨m2⟩ := hg
  exact Turing.TM2ComputableInPolyTime.comp m1 m2

/-- Boolean negation is computable in constant (hence polynomial) time. -/
theorem isPolyTime_not : IsPolyTime Bool.not := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Bool
      initialState := false
      m := fun _ =>
        .pop () (fun _ o => o.getD false)
          (.push () (fun b => !b)
            (.load (fun _ => false) .halt)) }
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := fun b =>
      { steps := 1
        evals_in_steps := by
          cases b <;> rfl
        steps_le_m := by simp } }⟩

/-- First projection `Prod.fst : α × β → α` is computable in linear (hence polynomial) time for
any `BitstringEncoding` types `α` and `β`. -/
theorem isPolyTime_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.fst : α × β → α) := by
  let tm : FinTM2 :=
    { K := Fin 3
      k₀ := 0
      k₁ := 2
      Γ := fun _ => Bool
      Λ := Fin 3
      main := 0
      σ := Option Bool
      initialState := none
      m := fun
        | 0 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v == some true)
                (.pop 0 (fun _ o => o)
                  (.push 1 (fun v => v.getD false)
                    (.load (fun _ => none) (.goto fun _ => 0))))
                (.load (fun _ => none) (.goto fun _ => 1)))
        | 1 =>
            .pop 0 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.load (fun _ => none) (.goto fun _ => 1))
                (.load (fun _ => none) (.goto fun _ => 2)))
        | 2 =>
            .pop 1 (fun _ o => o)
              (.branch (fun v => v.isSome)
                (.push 2 (fun v => v.getD false)
                  (.load (fun _ => none) (.goto fun _ => 2)))
                (.load (fun _ => none) .halt)) }
  let mkS (s0 s1 s2 : List Bool) : ∀ _ : Fin 3, List Bool
    | 0 => s0
    | 1 => s1
    | 2 => s2
  have hupd0 : ∀ s0 s0' s1 s2, Function.update (mkS s0 s1 s2) 0 s0' = mkS s0' s1 s2 := by
    intro s0 s0' s1 s2; funext k; fin_cases k <;> rfl
  have hupd1 : ∀ s0 s1 s1' s2, Function.update (mkS s0 s1 s2) 1 s1' = mkS s0 s1' s2 := by
    intro s0 s1 s1' s2; funext k; fin_cases k <;> rfl
  have hupd2 : ∀ s0 s1 s2 s2', Function.update (mkS s0 s1 s2) 2 s2' = mkS s0 s1 s2' := by
    intro s0 s1 s2 s2'; funext k; fin_cases k <;> rfl
  have hparse : ∀ (l rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 0, none, mkS (delimit l ++ rest) acc []⟩
        (some ⟨some 1, none, mkS rest (l.reverse ++ acc) []⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit [] ++ rest) acc []⟩ =
            some ⟨some 1, none, mkS rest acc []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, mkS, List.head?_cons, List.tail_cons, hupd0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest acc
        have hstep : tm.step ⟨some 0, none, mkS (delimit (b :: l) ++ rest) acc []⟩ =
            some ⟨some 0, none, mkS (delimit l ++ rest) (b :: acc) []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            mkS, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some,
            hupd0, hupd1]
          rfl
        have hrest := ih rest (b :: acc)
        have hrev : l.reverse ++ b :: acc = (b :: l).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hdrain : ∀ (rest s1 : List Bool),
      EvalsToInTime tm.step
        ⟨some 1, none, mkS rest s1 []⟩
        (some ⟨some 2, none, mkS [] s1 []⟩)
        (rest.length + 1) := by
    intro rest
    induction rest with
    | nil =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS [] s1 []⟩ =
            some ⟨some 2, none, mkS [] s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd0]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro s1
        have hstep : tm.step ⟨some 1, none, mkS (b :: rest) s1 []⟩ =
            some ⟨some 1, none, mkS rest s1 []⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, hupd0]
          rfl
        exact evalsToInTime_step hstep (ih s1)
  have hrev : ∀ (s1 acc : List Bool),
      EvalsToInTime tm.step
        ⟨some 2, none, mkS [] s1 acc⟩
        (some ⟨none, none, mkS [] [] (s1.reverse ++ acc)⟩)
        (s1.length + 1) := by
    intro s1
    induction s1 with
    | nil =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] [] acc⟩ =
            some ⟨none, none, mkS [] [] acc⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_nil, List.tail_nil,
            Option.isSome_none, cond_false, hupd1]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b s1 ih =>
        intro acc
        have hstep : tm.step ⟨some 2, none, mkS [] (b :: s1) acc⟩ =
            some ⟨some 2, none, mkS [] s1 (b :: acc)⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, mkS, List.head?_cons, List.tail_cons,
            Option.isSome_some, cond_true, Option.getD_some, hupd1, hupd2]
          rfl
        have hrest := ih (b :: acc)
        have hrev_eq : s1.reverse ++ b :: acc = (b :: s1).reverse ++ acc := by simp
        rw [hrev_eq] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + Polynomial.C 2
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some 0, none, mkS (delimit (bitEncode p.1) ++ bitEncode p.2) [] []⟩ := by
        change initList tm (List.map id (bitEncode p)) = _
        rw [List.map_id]
        unfold initList
        congr 1
        funext k
        fin_cases k <;> rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.1)) =
          ⟨none, none, mkS [] [] (bitEncode p.1)⟩ := by
        change haltList tm (List.map id (bitEncode p.1)) = _
        rw [List.map_id]
        unfold haltList
        congr 1
        funext k
        fin_cases k <;> rfl
      have hp1 := hparse (bitEncode p.1) (bitEncode p.2) []
      have hp2 := hdrain (bitEncode p.2) (bitEncode p.1).reverse
      have hp3 := hrev (bitEncode p.1).reverse []
      simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at hp1 hp3
      have hchain := (hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3
      rw [← hinit, ← hhalt] at hchain
      have hlen : (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
        change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
        rw [List.length_append, length_delimit]
      have hbound :
          (bitEncode p.1).length + 1 + ((bitEncode p.2).length + 1 + ((bitEncode p.1).length + 1)) ≤
            (Polynomial.X + Polynomial.C 2).eval (bitEncode p).length := by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        omega
      exact evalsToInTime_mono hchain hbound }⟩

/-- Second projection `Prod.snd : α × β → β` is computable in linear (hence polynomial) time for
any `BitstringEncoding` types `α` and `β`. -/
theorem isPolyTime_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime (Prod.snd : α × β → β) := by
  let tm : FinTM2 :=
    { K := Unit
      k₀ := ()
      k₁ := ()
      Γ := fun _ => Bool
      Λ := Unit
      main := ()
      σ := Option Bool
      initialState := none
      m := fun _ =>
        .pop () (fun _ o => o)
          (.branch (fun v => v == some true)
            (.pop () (fun _ _ => none) (.goto fun _ => ()))
            (.load (fun _ => none) .halt)) }
  have hskip : ∀ (l rest : List Bool),
      EvalsToInTime tm.step
        ⟨some (), none, fun _ => delimit l ++ rest⟩
        (some ⟨none, none, fun _ => rest⟩)
        (l.length + 1) := by
    intro l
    induction l with
    | nil =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit [] ++ rest⟩ =
            some ⟨none, none, fun _ => rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.nil_append, List.head?_cons, List.tail_cons]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b l ih =>
        intro rest
        have hstep : tm.step ⟨some (), none, fun _ => delimit (b :: l) ++ rest⟩ =
            some ⟨some (), none, fun _ => delimit l ++ rest⟩ := by
          simp only [FinTM2.step, TM2.step, tm, TM2.stepAux, delimit, List.cons_append,
            List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
          rfl
        exact evalsToInTime_step hstep (ih rest)
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X
    outputsFun := fun p => by
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun (bitEncode p)) =
          ⟨some (), none, fun _ => delimit (bitEncode p.1) ++ bitEncode p.2⟩ := by
        change initList tm (List.map id (bitEncode p)) = _
        rw [List.map_id]
        rfl
      have hhalt : haltList tm (List.map (Equiv.refl Bool).invFun (bitEncode p.2)) =
          ⟨none, none, fun _ => bitEncode p.2⟩ := by
        change haltList tm (List.map id (bitEncode p.2)) = _
        rw [List.map_id]
        rfl
      have hrun := hskip (bitEncode p.1) (bitEncode p.2)
      rw [← hinit, ← hhalt] at hrun
      have hbound : (bitEncode p.1).length + 1 ≤ Polynomial.X.eval (bitEncode p).length := by
        simp only [Polynomial.eval_X]
        change _ ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
        rw [List.length_append, length_delimit]
        omega
      exact evalsToInTime_mono hrun hbound }⟩

/-- **Closure of `P` under complement (`coP = P`):** `{ L | Lᶜ ∈ P } = P`. -/
theorem coP_eq_P_of_tm2 : { L | Lᶜ ∈ P } = P := by
  have hcompl : ∀ L : DecisionProblem, L ∈ P → Lᶜ ∈ P := fun L hL => by
    have heq : Lᶜ = Bool.not ∘ L := by
      funext x; rfl
    rw [P, Set.mem_ofPred_eq, heq]
    exact isPolyTime_comp hL isPolyTime_not
  ext L
  constructor
  · intro hLc
    have hLcc : Lᶜᶜ ∈ P := hcompl Lᶜ hLc
    simpa using hLcc
  · exact hcompl L

/-- **Every language in `P` is in `NP` (`P ⊆ NP`):** witnessed by the trivial verifier `L ∘ Prod.fst`
with witness length bound `0`. -/
theorem P_subset_NP_of_tm2 : P ⊆ NP := by
  intro L hL
  refine ⟨0, L ∘ Prod.fst, isPolyTime_comp isPolyTime_fst hL, fun x => ?_⟩
  constructor
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨_, _, hw⟩
    exact hw

/-- **Every language in `P` is in `BPP` (`P ⊆ BPP`):** witnessed by the deterministic verifier
`L ∘ Prod.fst` with `0` random bits (acceptance probability `1 ≥ 2/3`). -/
theorem P_subset_BPP_of_tm2 : P ⊆ BPP := by
  intro L hL
  refine ⟨0, L ∘ Prod.fst, isPolyTime_comp isPolyTime_fst hL, fun x => ?_⟩
  have hcard :
      (Finset.univ.filter fun r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool =>
        (L ∘ Prod.fst) (x, List.ofFn r) = L x).card = 1 := by
    have hfilt :
        (Finset.univ.filter fun r : Fin ((0 : Polynomial ℕ).eval x.length) → Bool =>
          (L ∘ Prod.fst) (x, List.ofFn r) = L x) = Finset.univ := by
      ext r
      simp
    rw [hfilt, Finset.card_univ]
    simp
  rw [hcard]
  norm_num

end ComplexityTheory
