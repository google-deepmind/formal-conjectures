/-
Copyright 2025 The Formal Conjectures Authors.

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
# Relations between complexity classes

This file states open conjectures and textbook facts about the relations between the complexity
classes P, NP, coNP and BPP. The P versus NP problem is in
`FormalConjectures.Millennium.PvsNP`.

*References:*
- [Wikipedia, P (complexity)](https://en.wikipedia.org/wiki/P_(complexity))
- [Wikipedia, co-NP](https://en.wikipedia.org/wiki/Co-NP)
- [Wikipedia, BPP (complexity)](https://en.wikipedia.org/wiki/BPP_(complexity))
-/

@[expose] public section

namespace ComplexityTheory

/--
**NP ≠ coNP**:

The conjecture that the complexity classes NP and coNP are not equal.
-/
@[category research open, AMS 68]
theorem NP_ne_coNP : NP ≠ coNP := by sorry

/--
**P = BPP**:

The conjecture that the complexity classes P and BPP are equal.
-/
@[category research open, AMS 68]
theorem P_eq_BPP : P = BPP := by sorry

/--
The theorem that the set of complements of languages in P is itself P.

This can be proven by observing that the boolean negation function is computable in polynomial time,
and that compositions of poly-time computable functions are also poly-time computable.
-/
@[category textbook, AMS 68]
theorem coP_eq_P :
    { L | Lᶜ ∈ P } = P := by
  sorry

/--
The theorem that P is a subset of NP.

This can be proven by observing that for any language in P,
we can construct a verifier that ignores the witness and simply runs the poly-time decider for the
language.
-/
@[category textbook, AMS 68, formal_proof using lean4 at
  "https://github.com/AItoBit/p-subset-np/blob/beaeee15c37af6efac518426e117861c00ff3acc/PSubsetNP.lean#L358"]
theorem P_subset_NP :
    P ⊆ NP := by
  sorry

/--
The theorem that P is a subset of coNP.
-/
@[category textbook, AMS 68]
theorem P_subset_coNP :
    P ⊆ coNP := by
  rw [coNP, ← coP_eq_P]
  simp only [Set.ofPred_subset_ofPred]
  intros L hL
  exact P_subset_NP hL

section PSubsetBPPHelpers

open BitstringEncoding Computability StateTransition Turing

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

private noncomputable def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ}
    {c : Option σ} {m : ℕ} (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private noncomputable def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ}
    {c : Option σ} {m₁ m₂ : ℕ} (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a c m₂ where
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

private inductive ProjStack (K : Type)
  | inp : ProjStack K
  | rev : ProjStack K
  | sub : K → ProjStack K
  deriving DecidableEq

private inductive ProjLabel (Λ : Type)
  | readFirst : ProjLabel Λ
  | dropSecond : ProjLabel Λ
  | loadSub : ProjLabel Λ
  | sub : Λ → ProjLabel Λ

private def ProjΓ (M : FinTM2) : ProjStack M.K → Type
  | .inp => Bool
  | .rev => Bool
  | .sub k => M.Γ k

private def mkProjStk {M : FinTM2} (inp rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : ProjStack M.K, List (ProjΓ M k)
  | .inp => inp
  | .rev => rev
  | .sub k => S k

@[category API, AMS 68]
private lemma update_mkProjStk_inp {M : FinTM2} (inp inp' rev : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    Function.update (mkProjStk inp rev S) .inp inp' = mkProjStk inp' rev S := by
  funext x
  cases x <;> (simp [mkProjStk, Function.update]; rfl)

@[category API, AMS 68]
private lemma update_mkProjStk_rev {M : FinTM2} (inp rev rev' : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    Function.update (mkProjStk inp rev S) .rev rev' = mkProjStk inp rev' S := by
  funext x
  cases x <;> (simp [mkProjStk, Function.update]; rfl)

@[category API, AMS 68]
private lemma update_mkProjStk_sub {M : FinTM2} (inp rev : List Bool)
    (S : ∀ k, List (M.Γ k)) (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkProjStk inp rev S) (.sub k) l =
      mkProjStk inp rev (Function.update S k l) := by
  funext x
  cases x with
  | inp => simp [mkProjStk, Function.update]; rfl
  | rev => simp [mkProjStk, Function.update]; rfl
  | sub k' =>
      by_cases h : k' = k
      · subst h; simp [mkProjStk, Function.update]; rfl
      · simp [mkProjStk, Function.update, h]; rfl

private def embedProj {M : FinTM2} :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (ProjΓ M) (ProjLabel M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.sub k) (fun s => f s.2) (embedProj q)
  | .peek k f q => .peek (.sub k) (fun s o => (s.1, f s.2 o)) (embedProj q)
  | .pop k f q => .pop (.sub k) (fun s o => (s.1, f s.2 o)) (embedProj q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedProj q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedProj q₁) (embedProj q₂)
  | .goto f => .goto (fun s => .sub (f s.2))
  | .halt => .halt

@[category API, AMS 68]
private lemma stepAux_embedProj {M : FinTM2}
    (q : TM2.Stmt M.Γ M.Λ M.σ) (vo : Option Bool) (v : M.σ)
    (inp rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    let r := TM2.stepAux q v S
    TM2.stepAux (embedProj q) (vo, v) (mkProjStk inp rev S) =
      ⟨r.l.map .sub, (vo, r.var), mkProjStk inp rev r.stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [embedProj, TM2.stepAux, mkProjStk]
      erw [update_mkProjStk_sub]
      exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
      simp only [embedProj, TM2.stepAux, mkProjStk]
      exact ih (f v (S k).head?) S
  | pop k f q ih =>
      simp only [embedProj, TM2.stepAux, mkProjStk]
      erw [update_mkProjStk_sub]
      exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
      simp only [embedProj, TM2.stepAux]
      exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedProj, TM2.stepAux]
      cases f v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [embedProj, TM2.stepAux]
  | halt => simp [embedProj, TM2.stepAux]

@[category API, AMS 68]
private lemma iterate_step_embedProj {M : FinTM2}
    (m_host : ProjLabel M.Λ → TM2.Stmt (ProjΓ M) (ProjLabel M.Λ) (Option Bool × M.σ))
    (hm : ∀ l : M.Λ, m_host (.sub l) = embedProj (M.m l)) :
    ∀ (steps : ℕ) (l : M.Λ) (v v' : M.σ) (S S' : ∀ k, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.sub l), (none, v), mkProjStk [] [] S⟩) =
        some ⟨none, (none, v'), mkProjStk [] [] S'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v v' S S' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v v' S S' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v, S⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.sub l), (none, v), mkProjStk [] [] S⟩) = _
      have hMstep : M.step ⟨some l, v, S⟩ = some (TM2.stepAux (M.m l) v S) := rfl
      have hHstep : TM2.step m_host ⟨some (.sub l), (none, v), mkProjStk [] [] S⟩ =
          some (TM2.stepAux (embedProj (M.m l)) (none, v) (mkProjStk [] [] S)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedProj]
      rcases hr : TM2.stepAux (M.m l) v S with ⟨rl, rv, rs⟩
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
          exact ih l' rv v' rs S' h

@[category API, AMS 68]
private lemma isPolyTime_comp_fst {L : DecisionProblem} (hL : IsPolyTime L) :
    IsPolyTime (fun q : List Bool × List Bool => L q.1) := by
  obtain ⟨h⟩ := hL
  let M := h.tm
  let : Fintype M.K := M.kFin
  let : Fintype M.Λ := M.ΛFin
  let : Fintype M.σ := M.σFin
  let : Fintype (ProjStack M.K) :=
    Fintype.ofEquiv (Fin 2 ⊕ M.K)
      { toFun := fun
          | .inl 0 => .inp
          | .inl 1 => .rev
          | .inr k => .sub k
        invFun := fun
          | .inp => .inl 0
          | .rev => .inl 1
          | .sub k => .inr k
        left_inv := fun x => by
          rcases x with i | k
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let : Fintype (ProjLabel M.Λ) :=
    Fintype.ofEquiv (Fin 3 ⊕ M.Λ)
      { toFun := fun
          | .inl 0 => .readFirst
          | .inl 1 => .dropSecond
          | .inl 2 => .loadSub
          | .inr l => .sub l
        invFun := fun
          | .readFirst => .inl 0
          | .dropSecond => .inl 1
          | .loadSub => .inl 2
          | .sub l => .inr l
        left_inv := fun x => by
          rcases x with i | l
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := ProjStack M.K
      k₀ := .inp
      k₁ := .sub M.k₁
      Γ := ProjΓ M
      Λ := ProjLabel M.Λ
      main := .readFirst
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .readFirst =>
            .pop .inp (fun s o => (o, s.2))
              (.branch (fun s => s.1 == some true)
                (.pop .inp (fun s o => (o, s.2))
                  (.push .rev (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .readFirst))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .dropSecond)))
        | .dropSecond =>
            .pop .inp (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .dropSecond))
                (.load (fun s => (none, s.2)) (.goto fun _ => .loadSub)))
        | .loadSub =>
            .pop .rev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.sub M.k₀) (fun s => h.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .loadSub)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .sub M.main)))
        | .sub l => embedProj (M.m l) }
  have hp0 : ∀ (u rest acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .readFirst, (none, M.initialState), mkProjStk (delimit u ++ rest) acc (fun _ => [])⟩
        (some ⟨some .dropSecond, (none, M.initialState),
          mkProjStk rest (u.reverse ++ acc) (fun _ => [])⟩)
        (u.length + 1) := by
    intro u
    induction u with
    | nil =>
        intro rest acc
        have hstep : tm.step
            ⟨some .readFirst, (none, M.initialState),
              mkProjStk (delimit [] ++ rest) acc (fun _ => [])⟩ =
            some ⟨some .dropSecond, (none, M.initialState), mkProjStk rest acc (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .readFirst) _ _) = _
          dsimp only [tm, TM2.stepAux, mkProjStk, ProjΓ, delimit]
          simp only [List.singleton_append, List.head?_cons, List.tail_cons]
          change some (TM2.Cfg.mk (some ProjLabel.dropSecond) (none, M.initialState) _) = _
          congr 1; congr 1
          erw [update_mkProjStk_inp]
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b u ih =>
        intro rest acc
        have hstep : tm.step
            ⟨some .readFirst, (none, M.initialState),
              mkProjStk (delimit (b :: u) ++ rest) acc (fun _ => [])⟩ =
            some ⟨some .readFirst, (none, M.initialState),
              mkProjStk (delimit u ++ rest) (b :: acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .readFirst) _ _) = _
          dsimp only [tm, TM2.stepAux, mkProjStk, ProjΓ, delimit]
          simp only [List.cons_append, List.head?_cons, List.tail_cons, beq_self_eq_true, cond_true]
          erw [update_mkProjStk_inp]
          dsimp only [mkProjStk]
          simp only [List.head?_cons, List.tail_cons, Option.getD_some]
          congr 1; congr 1
          erw [update_mkProjStk_inp, update_mkProjStk_rev]
          rfl
        have hrest := ih rest (b :: acc)
        have hrev : u.reverse ++ b :: acc = (b :: u).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hp1 : ∀ (rest rev : List Bool),
      EvalsToInTime tm.step
        ⟨some .dropSecond, (none, M.initialState), mkProjStk rest rev (fun _ => [])⟩
        (some ⟨some .loadSub, (none, M.initialState), mkProjStk [] rev (fun _ => [])⟩)
        (rest.length + 1) := by
    intro rest
    induction rest with
    | nil =>
        intro rev
        have hstep : tm.step
            ⟨some .dropSecond, (none, M.initialState), mkProjStk [] rev (fun _ => [])⟩ =
            some ⟨some .loadSub, (none, M.initialState), mkProjStk [] rev (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dropSecond) _ _) = _
          dsimp only [tm, TM2.stepAux, mkProjStk, ProjΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkProjStk_inp]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b rest ih =>
        intro rev
        have hstep : tm.step
            ⟨some .dropSecond, (none, M.initialState), mkProjStk (b :: rest) rev (fun _ => [])⟩ =
            some ⟨some .dropSecond, (none, M.initialState), mkProjStk rest rev (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dropSecond) _ _) = _
          dsimp only [tm, TM2.stepAux, mkProjStk, ProjΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkProjStk_inp]
        exact evalsToInTime_step hstep (ih rev)
  have hp2 : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .loadSub, (none, M.initialState),
          mkProjStk [] xs (initList M (acc.map h.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.sub M.main), (none, M.initialState),
          mkProjStk [] [] (initList M ((xs.reverse ++ acc).map h.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .loadSub, (none, M.initialState),
              mkProjStk [] [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.sub M.main), (none, M.initialState),
              mkProjStk [] [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkProjStk, ProjΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkProjStk_rev]
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .loadSub, (none, M.initialState),
              mkProjStk [] (b :: xs) (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .loadSub, (none, M.initialState),
              mkProjStk [] xs (initList M ((b :: acc).map h.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkProjStk, ProjΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
            Option.getD_some]
          congr 1; congr 1
          erw [update_mkProjStk_rev, update_mkProjStk_sub]
          dsimp only [mkProjStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := h.outputAlphabet
    time := Polynomial.X + Polynomial.C 2 + h.time
    outputsFun := fun ⟨x, w⟩ => by
      let u : List Bool := bitEncode x
      let v : List Bool := bitEncode w
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w))) =
          ⟨some .readFirst, (none, M.initialState), mkProjStk (delimit u ++ v) [] (fun _ => [])⟩ := by
        unfold initList
        congr 1
        funext k
        cases k with
        | inp => simp [tm, mkProjStk]; exact List.map_id _
        | rev => rfl
        | sub _ => rfl
      have hhalt : haltList tm (List.map h.outputAlphabet.invFun
            ((BitstringEncoding.toEncoding (α := Bool)).encode (L x))) =
          ⟨none, (none, M.initialState),
            mkProjStk [] [] (haltList M (List.map h.outputAlphabet.invFun (bitEncode (L x)))).stk⟩ := by
        unfold haltList
        congr 1
        funext k
        cases k with
        | inp => simp [tm, mkProjStk]; rfl
        | rev => simp [tm, mkProjStk]; rfl
        | sub k' =>
            by_cases hk : k' = M.k₁
            · subst hk; simp [tm, mkProjStk]; rfl
            · simp [tm, mkProjStk, hk]; rfl
      have h1 : EvalsToInTime tm.step
          (initList tm (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w))))
          (some ⟨some .dropSecond, (none, M.initialState),
            mkProjStk v u.reverse (fun _ => [])⟩)
          (u.length + 1) := by
        rw [hinit]
        have h' := hp0 u v []
        rw [List.append_nil] at h'
        exact h'
      have h2 := hp1 v u.reverse
      have h3 : EvalsToInTime tm.step
          ⟨some .loadSub, (none, M.initialState), mkProjStk [] u.reverse (fun _ => [])⟩
          (some ⟨some (.sub M.main), (none, M.initialState),
            mkProjStk [] [] (initList M (u.map h.inputAlphabet.invFun)).stk⟩)
          (u.length + 1) := by
        have hnil : (initList M ([].map h.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h' := hp2 u.reverse []
        rw [hnil, List.reverse_reverse, List.append_nil, List.length_reverse] at h'
        exact h'
      have h4_raw := h.outputsFun x
      have h4 : EvalsToInTime tm.step
          ⟨some (.sub M.main), (none, M.initialState),
            mkProjStk [] [] (initList M (u.map h.inputAlphabet.invFun)).stk⟩
          (some (haltList tm (List.map h.outputAlphabet.invFun
            ((BitstringEncoding.toEncoding (α := Bool)).encode (L x)))))
          (h.time.eval u.length) := by
        rw [hhalt]
        exact ⟨⟨h4_raw.steps, iterate_step_embedProj tm.m (fun _ => rfl) h4_raw.steps
          M.main M.initialState M.initialState _ _ h4_raw.evals_in_steps⟩, h4_raw.steps_le_m⟩
      have hchain := ((h1.trans _ _ _ _ _ _ h2).trans _ _ _ _ _ _ h3).trans _ _ _ _ _ _ h4
      let N := ((BitstringEncoding.toEncoding (α := List Bool × List Bool)).encode (x, w)).length
      have hN : N = 2 * u.length + 1 + v.length := by
        change (delimit u ++ v).length = _
        rw [List.length_append, length_delimit]
      have htime : h.time.eval u.length ≤ h.time.eval N :=
        poly_eval_mono h.time (by omega)
      refine evalsToInTime_mono hchain ?_
      change h.time.eval u.length + (u.length + 1 + (v.length + 1 + (u.length + 1))) ≤
        (Polynomial.X + Polynomial.C 2 + h.time).eval N
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega }⟩

end PSubsetBPPHelpers

/--
The theorem that P is a subset of BPP.

This can be proven by observing that for any language in P,
we can construct a randomized decider that ignores the random bits
and simply runs the poly-time decider for the language.
-/
@[category textbook, AMS 68]
theorem P_subset_BPP :
    P ⊆ BPP := by
  intro L hL
  refine ⟨0, fun q => L q.1, isPolyTime_comp_fst hL, fun x => ?_⟩
  simp
  norm_num

end ComplexityTheory
