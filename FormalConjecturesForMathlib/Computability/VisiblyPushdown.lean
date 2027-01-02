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

public import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

/-!
# Visibly pushdown automata and languages

A **visibly pushdown automaton** [AM04] is a pushdown automaton whose input letters are split into
call, internal and return letters. A call letter pushes one stack symbol, an internal letter does
not touch the stack, and a return letter pops one stack symbol. On the empty stack, a return letter
reads the bottom of the stack (here `none`) and leaves the stack empty. There are no
ε-transitions. A word is accepted when some run from an initial state and the empty stack ends in
a final state, whatever the stack then holds.

A **visibly pushdown language** is the language of such an automaton with finitely many states and
stack symbols. `Language.IsVPLOver kind L` fixes the split `kind` of the alphabet, and
`Language.IsVPL L` allows any split.

*References:*
* [AM04] R. Alur and P. Madhusudan, *Visibly pushdown languages*, Proceedings of the 36th Annual
  ACM Symposium on Theory of Computing (STOC 2004), 202-211,
  https://doi.org/10.1145/1007352.1007390
-/

/-- The role of a letter in a visibly pushdown alphabet. -/
inductive VPLetter
  /-- A call letter pushes a stack symbol. -/
  | call
  /-- An internal letter does not touch the stack. -/
  | int
  /-- A return letter pops a stack symbol. -/
  | ret
  deriving DecidableEq

/-- A nondeterministic visibly pushdown automaton over the alphabet `α`, with states `σ` and stack
symbols `Γ`. The map `kind` splits the alphabet into call, internal and return letters. -/
structure VPA (α : Type*) (σ : Type*) (Γ : Type*) where
  /-- The role of each letter. -/
  kind : α → VPLetter
  /-- The initial states. -/
  start : Set σ
  /-- The final states. -/
  accept : Set σ
  /-- The transitions on a call letter: the next state and the pushed stack symbol. -/
  call : σ → α → Set (σ × Γ)
  /-- The transitions on an internal letter. -/
  int : σ → α → Set σ
  /-- The transitions on a return letter, given the popped stack symbol, or `none` on the empty
  stack. -/
  ret : σ → α → Option Γ → Set σ

namespace VPA

variable {α σ Γ : Type*} (M : VPA α σ Γ)

/-- One step of `M` between configurations (state, stack). The head of the list is the top of
the stack. -/
def Step : σ × List Γ → α → σ × List Γ → Prop
  | (p, s), a, (q, t) =>
    match M.kind a, s with
    | .call, _ => ∃ γ, (q, γ) ∈ M.call p a ∧ t = γ :: s
    | .int, _ => q ∈ M.int p a ∧ t = s
    | .ret, [] => q ∈ M.ret p a none ∧ t = []
    | .ret, γ :: s' => q ∈ M.ret p a (some γ) ∧ t = s'

/-- `M.Run c w d` holds when reading the word `w` can take `M` from the configuration `c` to the
configuration `d`. -/
def Run : σ × List Γ → List α → σ × List Γ → Prop
  | c, [], d => d = c
  | c, a :: w, d => ∃ e, M.Step c a e ∧ Run e w d

/-- The language of `M`: the words with a run from an initial state and the empty stack to a
final state. -/
def accepts : Language α :=
  {w | ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept}

@[simp]
theorem run_nil {c d : σ × List Γ} : M.Run c [] d ↔ d = c :=
  Iff.rfl

theorem run_cons {c d : σ × List Γ} {a : α} {w : List α} :
    M.Run c (a :: w) d ↔ ∃ e, M.Step c a e ∧ M.Run e w d :=
  Iff.rfl

theorem run_append {c d : σ × List Γ} {u v : List α} :
    M.Run c (u ++ v) d ↔ ∃ e, M.Run c u e ∧ M.Run e v d := by
  induction u generalizing c with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, run_cons, ih]
    constructor
    · rintro ⟨e, he, f, hf, hd⟩
      exact ⟨f, ⟨e, he, hf⟩, hd⟩
    · rintro ⟨f, ⟨e, he, hf⟩, hd⟩
      exact ⟨e, he, f, hf, hd⟩

theorem mem_accepts {w : List α} :
    w ∈ M.accepts ↔ ∃ q ∈ M.start, ∃ d, M.Run (q, []) w d ∧ d.1 ∈ M.accept :=
  Iff.rfl

/-- The stack height after reading `w` from initial height `h`, determined solely by `kind`. -/
def stackHeight (kind : α → VPLetter) : ℕ → List α → ℕ
  | h, [] => h
  | h, a :: w =>
    match kind a with
    | .call => stackHeight kind (h + 1) w
    | .int => stackHeight kind h w
    | .ret => stackHeight kind (h - 1) w

@[simp]
theorem stackHeight_nil (kind : α → VPLetter) (h : ℕ) : stackHeight kind h [] = h :=
  rfl

theorem stackHeight_append (kind : α → VPLetter) (h : ℕ) (u v : List α) :
    stackHeight kind h (u ++ v) = stackHeight kind (stackHeight kind h u) v := by
  induction u generalizing h with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, stackHeight]
    cases kind a <;> exact ih _

theorem stackHeight_replicate_ret {kind : α → VPLetter} {b : α} (hb : kind b = .ret) (h m : ℕ) :
    stackHeight kind h (List.replicate m b) = h - m := by
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, stackHeight, hb, ih]
    omega

/-- Every run of `M` ends with stack length equal to `stackHeight M.kind s.length w`. -/
theorem Run.length_stack {M : VPA α σ Γ} {p q : σ} {s t : List Γ} {w : List α}
    (hr : M.Run (p, s) w (q, t)) : t.length = stackHeight M.kind s.length w := by
  induction w generalizing p s with
  | nil =>
    cases hr
    rfl
  | cons a w ih =>
    rcases hr with ⟨⟨r, s'⟩, hstep, hrun⟩
    have hlen : s'.length = match M.kind a with
        | .call => s.length + 1
        | .int => s.length
        | .ret => s.length - 1 := by
      simp only [Step] at hstep
      cases hk : M.kind a <;> simp only [hk] at hstep
      · rcases hstep with ⟨γ, _, rfl⟩; rfl
      · rcases hstep with ⟨_, rfl⟩; rfl
      · cases s with
        | nil => rcases hstep with ⟨_, rfl⟩; rfl
        | cons γ s'' => rcases hstep with ⟨_, rfl⟩; simp
    rw [ih hrun, stackHeight]
    cases hk : M.kind a <;> simp only [hk] at hlen <;> rw [hlen]

/-- A run from the empty stack on a zero-height word ends with the empty stack. -/
theorem Run.stack_eq_nil {M : VPA α σ Γ} {p q : σ} {t : List Γ} {w : List α}
    (hr : M.Run (p, []) w (q, t)) (hw : stackHeight M.kind 0 w = 0) : t = [] := by
  have hlen := hr.length_stack
  rw [List.length_nil, hw] at hlen
  exact List.eq_nil_of_length_eq_zero hlen

/-- The set of states reachable from `M.start` and the empty stack with empty final stack. -/
def reachEmpty (v : List α) : Set σ :=
  {q | ∃ q₀ ∈ M.start, M.Run (q₀, []) v (q, [])}

/-- Two zero-height words with the same empty-stack reachable set have identical continuations. -/
theorem accepts_append_iff_of_reachEmpty_eq {M : VPA α σ Γ} {v₁ v₂ : List α}
    (h₁ : stackHeight M.kind 0 v₁ = 0) (h₂ : stackHeight M.kind 0 v₂ = 0)
    (heq : M.reachEmpty v₁ = M.reachEmpty v₂) (w : List α) :
    v₁ ++ w ∈ M.accepts ↔ v₂ ++ w ∈ M.accepts := by
  have hchar : ∀ {v : List α}, stackHeight M.kind 0 v = 0 →
      (v ++ w ∈ M.accepts ↔ ∃ p ∈ M.reachEmpty v, ∃ d, M.Run (p, []) w d ∧ d.1 ∈ M.accept) := by
    intro v hv
    simp only [mem_accepts, run_append, reachEmpty, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q₀, hq₀, d, ⟨⟨p, s⟩, hrun₁, hrun₂⟩, hacc⟩
      have hs : s = [] := hrun₁.stack_eq_nil hv
      subst hs
      exact ⟨p, ⟨q₀, hq₀, hrun₁⟩, d, hrun₂, hacc⟩
    · rintro ⟨p, ⟨q₀, hq₀, hrun₁⟩, d, hrun₂, hacc⟩
      exact ⟨q₀, hq₀, d, ⟨(p, []), hrun₁, hrun₂⟩, hacc⟩
  rw [hchar h₁, hchar h₂, heq]

/-- Padding `u` with a return letter `b` yields two equivalent empty-stack continuations within
`2 ^ Fintype.card σ` extra copies of `b`. -/
theorem exists_emptyStack_equiv [Fintype σ] {b : α} (hb : M.kind b = .ret) (u : List α) :
    ∃ i j : ℕ, i < j ∧ j ≤ 2 ^ Fintype.card σ ∧ ∀ w : List α,
      u ++ List.replicate (stackHeight M.kind 0 u + i) b ++ w ∈ M.accepts ↔
        u ++ List.replicate (stackHeight M.kind 0 u + j) b ++ w ∈ M.accepts := by
  classical
  let h := stackHeight M.kind 0 u
  let K := 2 ^ Fintype.card σ
  let f : Fin (K + 1) → Set σ := fun k => M.reachEmpty (u ++ List.replicate (h + k.val) b)
  have hcard : Fintype.card (Set σ) < Fintype.card (Fin (K + 1)) := by
    simp [K]
  obtain ⟨a, c, hne, hfac⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hzero : ∀ k : ℕ, stackHeight M.kind 0 (u ++ List.replicate (h + k) b) = 0 := by
    intro k
    rw [stackHeight_append, stackHeight_replicate_ret hb]
    omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact ⟨a.val, c.val, hlt, Nat.le_of_lt_succ c.isLt,
      M.accepts_append_iff_of_reachEmpty_eq (hzero a.val) (hzero c.val) hfac⟩
  · exact ⟨c.val, a.val, hlt, Nat.le_of_lt_succ a.isLt,
      M.accepts_append_iff_of_reachEmpty_eq (hzero c.val) (hzero a.val) hfac.symm⟩

/-- A VPA with no return letters never reads the stack, so its language is regular. -/
theorem isRegular_of_forall_kind_ne_ret {α : Type*} {σ Γ : Type} [Fintype σ]
    (M : VPA α σ Γ) (hno : ∀ a, M.kind a ≠ .ret) : M.accepts.IsRegular := by
  classical
  have hrun_indep : ∀ (w : List α) (p q : σ) (s₁ s₂ : List Γ),
      (∃ t, M.Run (p, s₁) w (q, t)) ↔ (∃ t, M.Run (p, s₂) w (q, t)) := by
    intro w
    induction w with
    | nil =>
      intro p q s₁ s₂
      simp [run_nil]
    | cons a w ih =>
      intro p q s₁ s₂
      simp only [run_cons]
      have hne := hno a
      cases hk : M.kind a
      · constructor <;>
        · rintro ⟨t, ⟨r, s'⟩, hstep, hrun⟩
          simp only [Step, hk] at hstep
          rcases hstep with ⟨γ, hcall, rfl⟩
          obtain ⟨t', hrun'⟩ := (ih r q _ _).1 ⟨t, hrun⟩
          exact ⟨t', (r, _), by simp only [Step, hk]; exact ⟨γ, hcall, rfl⟩, hrun'⟩
      · constructor <;>
        · rintro ⟨t, ⟨r, s'⟩, hstep, hrun⟩
          simp only [Step, hk] at hstep
          rcases hstep with ⟨hint, rfl⟩
          obtain ⟨t', hrun'⟩ := (ih r q _ _).1 ⟨t, hrun⟩
          exact ⟨t', (r, _), by simp only [Step, hk]; exact ⟨hint, rfl⟩, hrun'⟩
      · exact absurd hk hne
  let D : DFA α (Set σ) :=
    { step := fun A a =>
        {q | ∃ p ∈ A, match M.kind a with
          | .call => ∃ γ, (q, γ) ∈ M.call p a
          | .int => q ∈ M.int p a
          | .ret => False}
      start := M.start
      accept := {A | ∃ q ∈ A, q ∈ M.accept} }
  have heval : ∀ (w : List α) (A : Set σ),
      D.evalFrom A w = {q | ∃ p ∈ A, ∃ t, M.Run (p, []) w (q, t)} := by
    intro w
    induction w with
    | nil =>
      intro A
      ext q
      simp [DFA.evalFrom_nil, run_nil]
    | cons a w ih =>
      intro A
      rw [DFA.evalFrom_cons, ih]
      ext q
      simp only [Set.mem_ofPred_eq, run_cons]
      have hne := hno a
      cases hk : M.kind a
      · constructor
        · rintro ⟨r, ⟨p, hp, hcall⟩, t, hrun⟩
          simp only [hk] at hcall
          rcases hcall with ⟨γ, hγ⟩
          obtain ⟨t', hrun'⟩ := (hrun_indep w r q [] [γ]).1 ⟨t, hrun⟩
          exact ⟨p, hp, t', (r, [γ]), by simp only [Step, hk]; exact ⟨γ, hγ, rfl⟩, hrun'⟩
        · rintro ⟨p, hp, t, ⟨r, s'⟩, hstep, hrun⟩
          simp only [Step, hk] at hstep
          rcases hstep with ⟨γ, hγ, rfl⟩
          obtain ⟨t', hrun'⟩ := (hrun_indep w r q [γ] []).1 ⟨t, hrun⟩
          exact ⟨r, ⟨p, hp, by simp only [hk]; exact ⟨γ, hγ⟩⟩, t', hrun'⟩
      · constructor
        · rintro ⟨r, ⟨p, hp, hint⟩, t, hrun⟩
          simp only [hk] at hint
          exact ⟨p, hp, t, (r, []), by simp [Step, hk, hint], hrun⟩
        · rintro ⟨p, hp, t, ⟨r, s'⟩, hstep, hrun⟩
          simp only [Step, hk] at hstep
          rcases hstep with ⟨hint, rfl⟩
          exact ⟨r, ⟨p, hp, by simp only [hk]; exact hint⟩, t, hrun⟩
      · exact absurd hk hne
  refine ⟨Set σ, inferInstance, D, ?_⟩
  ext w
  simp only [DFA.mem_accepts, DFA.eval, heval, VPA.mem_accepts, Set.mem_ofPred_eq, D]
  constructor
  · rintro ⟨q, ⟨p, hp, t, hrun⟩, hacc⟩
    exact ⟨p, hp, (q, t), hrun, hacc⟩
  · rintro ⟨p, hp, ⟨q, t⟩, hrun, hacc⟩
    exact ⟨q, ⟨p, hp, t, hrun⟩, hacc⟩

/-- If a letter encoding `enc` maps every letter to a zero-height word and preserves acceptance
of `M`, then `M.accepts` is regular. -/
theorem isRegular_of_encode_zero_height {α : Type*} {σ Γ : Type} [Fintype σ]
    (M : VPA α σ Γ) (enc : α → List α)
    (hzero : ∀ a, stackHeight M.kind 0 (enc a) = 0)
    (hequiv : ∀ w : List α, w.flatMap enc ∈ M.accepts ↔ w ∈ M.accepts) :
    M.accepts.IsRegular := by
  classical
  have hzero_word : ∀ w : List α, stackHeight M.kind 0 (w.flatMap enc) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.flatMap_cons, stackHeight_append, hzero a, ih]
  let D : DFA α (Set σ) :=
    { step := fun A a => {q | ∃ p ∈ A, M.Run (p, []) (enc a) (q, [])}
      start := M.start
      accept := {A | ∃ q ∈ A, q ∈ M.accept} }
  have heval : ∀ (w : List α) (A : Set σ),
      D.evalFrom A w = {q | ∃ p ∈ A, M.Run (p, []) (w.flatMap enc) (q, [])} := by
    intro w
    induction w with
    | nil =>
      intro A
      ext q
      simp [DFA.evalFrom_nil, run_nil]
    | cons a w ih =>
      intro A
      rw [DFA.evalFrom_cons, ih]
      ext q
      simp only [List.flatMap_cons, run_append, Set.mem_ofPred_eq, D]
      constructor
      · rintro ⟨r, ⟨p, hp, hr₁⟩, hr₂⟩
        exact ⟨p, hp, (r, []), hr₁, hr₂⟩
      · rintro ⟨p, hp, ⟨r, s⟩, hr₁, hr₂⟩
        have hs : s = [] := hr₁.stack_eq_nil (hzero a)
        subst hs
        exact ⟨r, ⟨p, hp, hr₁⟩, hr₂⟩
  refine ⟨Set σ, inferInstance, D, ?_⟩
  ext w
  rw [← hequiv w]
  simp only [DFA.mem_accepts, DFA.eval, heval, VPA.mem_accepts, Set.mem_ofPred_eq, D]
  constructor
  · rintro ⟨q, ⟨p, hp, hrun⟩, hacc⟩
    exact ⟨p, hp, (q, []), hrun, hacc⟩
  · rintro ⟨p, hp, ⟨q, s⟩, hrun, hacc⟩
    have hs : s = [] := hrun.stack_eq_nil (hzero_word w)
    subst hs
    exact ⟨q, ⟨p, hp, hrun⟩, hacc⟩

end VPA

namespace DFA

variable {α σ : Type*}

/-- A DFA as a visibly pushdown automaton whose letters are all internal. -/
def toVPA (M : DFA α σ) : VPA α σ Unit where
  kind _ := .int
  start := {M.start}
  accept := M.accept
  call _ _ := ∅
  int p a := {M.step p a}
  ret _ _ _ := ∅

theorem toVPA_run (M : DFA α σ) (w : List α) (p : σ) (s : List Unit) (d : σ × List Unit) :
    M.toVPA.Run (p, s) w d ↔ d = (M.evalFrom p w, s) := by
  induction w generalizing p with
  | nil => simp
  | cons a w ih =>
    rw [VPA.run_cons, evalFrom_cons]
    constructor
    · rintro ⟨⟨q, t⟩, ⟨hq, rfl⟩, hr⟩
      rw [Set.mem_singleton_iff.mp hq] at hr
      exact (ih _).1 hr
    · rintro rfl
      exact ⟨(M.step p a, s), ⟨Set.mem_singleton _, rfl⟩, (ih _).2 rfl⟩

@[simp]
theorem toVPA_accepts (M : DFA α σ) : M.toVPA.accepts = M.accepts := by
  ext w
  rw [VPA.mem_accepts, mem_accepts]
  constructor
  · rintro ⟨q, hq, d, hd, hacc⟩
    rw [toVPA_run] at hd
    subst hd
    rw [Set.mem_singleton_iff.mp hq] at hacc
    exact hacc
  · intro h
    exact ⟨M.start, Set.mem_singleton _, _, (M.toVPA_run w _ _ _).2 rfl, h⟩

end DFA

namespace Language

variable {α : Type*}

/-- `L` is a visibly pushdown language over the split `kind` of its alphabet: some visibly
pushdown automaton with this split and finitely many states and stack symbols accepts `L`. -/
def IsVPLOver (kind : α → VPLetter) (L : Language α) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : VPA α σ Γ), M.kind = kind ∧ M.accepts = L

/-- `L` is a visibly pushdown language: it is a visibly pushdown language over some split of its
alphabet into call, internal and return letters. -/
def IsVPL (L : Language α) : Prop :=
  ∃ kind : α → VPLetter, L.IsVPLOver kind

/-- A regular language is a visibly pushdown language whose letters are all internal. -/
theorem IsRegular.isVPLOver_int {L : Language α} (h : L.IsRegular) :
    L.IsVPLOver fun _ => .int := by
  obtain ⟨σ, _, M, rfl⟩ := h
  exact ⟨σ, Unit, inferInstance, inferInstance, M.toVPA, rfl, M.toVPA_accepts⟩

/-- Every regular language is a visibly pushdown language. -/
theorem IsRegular.isVPL {L : Language α} (h : L.IsRegular) : L.IsVPL :=
  ⟨_, h.isVPLOver_int⟩

/-- If `val : α → G` induces a surjective word product `List α → G` onto a group `G`, then any
subset `S ⊆ G` whose full preimage is a visibly pushdown language over `kind` has regular full
preimage. -/
theorem IsVPLOver.isRegular_of_group_preimage {G : Type*} [Group G]
    {kind : α → VPLetter} (val : α → G)
    (hsurj : Function.Surjective fun w : List α => (w.map val).prod) (S : Set G)
    (h : IsVPLOver kind {w : List α | (w.map val).prod ∈ S}) :
    IsRegular {w : List α | (w.map val).prod ∈ S} := by
  obtain ⟨σ, Γ, _, _, M, -, hacc⟩ := h
  rw [← hacc]
  by_cases hret : ∃ b : α, M.kind b = .ret
  · obtain ⟨b₀, hb₀⟩ := hret
    let K := 2 ^ Fintype.card σ
    let L := K.factorial
    have hL_pos : 0 < L := Nat.factorial_pos K
    have hinv : ∀ x z : G, x * z ∈ S ↔ x * val b₀ ^ L * z ∈ S := by
      intro x z
      obtain ⟨u, hu⟩ := hsurj x
      obtain ⟨i, j, hij, hj, heq⟩ := M.exists_emptyStack_equiv hb₀ u
      let h₀ := VPA.stackHeight M.kind 0 u
      have hstep : ∀ y : G, x * y ∈ S ↔ x * val b₀ ^ (j - i) * y ∈ S := by
        intro y
        obtain ⟨w, hw⟩ := hsurj ((val b₀ ^ (h₀ + i))⁻¹ * y)
        have hmem := heq w
        rw [hacc] at hmem
        change ((u ++ List.replicate (h₀ + i) b₀ ++ w).map val).prod ∈ S ↔
          ((u ++ List.replicate (h₀ + j) b₀ ++ w).map val).prod ∈ S at hmem
        simp only [List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
          hu, hw, mul_assoc] at hmem
        have h1 : val b₀ ^ (h₀ + i) * ((val b₀ ^ (h₀ + i))⁻¹ * y) = y :=
          mul_inv_cancel_left _ _
        have h2 : val b₀ ^ (h₀ + j) * ((val b₀ ^ (h₀ + i))⁻¹ * y) = val b₀ ^ (j - i) * y := by
          have hadd : h₀ + j = (j - i) + (h₀ + i) := by omega
          rw [hadd, pow_add, mul_assoc, mul_inv_cancel_left]
        rwa [h1, h2, ← mul_assoc x (val b₀ ^ (j - i)) y] at hmem
      obtain ⟨m, hm⟩ := Nat.dvd_factorial (show 0 < j - i by omega) (show j - i ≤ K by omega)
      have hiter : ∀ t : ℕ, ∀ y : G, x * y ∈ S ↔ x * val b₀ ^ ((j - i) * t) * y ∈ S := by
        intro t
        induction t with
        | zero =>
          intro y
          simp
        | succ t ih =>
          intro y
          rw [ih y, mul_assoc x, hstep (val b₀ ^ ((j - i) * t) * y),
            mul_assoc x (val b₀ ^ (j - i)), ← mul_assoc (val b₀ ^ (j - i)), ← pow_add,
            ← mul_assoc x, Nat.add_comm (j - i), ← Nat.mul_succ]
      have hL : L = (j - i) * m := hm
      exact hL ▸ hiter m z
    let enc : α → List α := fun c =>
      match M.kind c with
      | .call => c :: List.replicate L b₀
      | .int => [c]
      | .ret => [c]
    refine M.isRegular_of_encode_zero_height enc ?_ ?_
    · intro c
      cases hk : M.kind c
      · simp only [enc, hk, VPA.stackHeight, VPA.stackHeight_replicate_ret hb₀]
        omega
      · simp [enc, hk, VPA.stackHeight]
      · simp [enc, hk, VPA.stackHeight]
    · intro w
      rw [hacc]
      change ((w.flatMap enc).map val).prod ∈ S ↔ (w.map val).prod ∈ S
      have hwalk : ∀ x z : G,
          x * ((w.flatMap enc).map val).prod * z ∈ S ↔ x * (w.map val).prod * z ∈ S := by
        induction w with
        | nil =>
          intro x z
          simp
        | cons c w ih =>
          intro x z
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
            List.prod_cons]
          cases hk : M.kind c
          · have hce : enc c = c :: List.replicate L b₀ := by simp [enc, hk]
            rw [hce]
            simp only [List.map_cons, List.prod_cons, List.map_replicate, List.prod_replicate]
            rw [← mul_assoc x (val c * val b₀ ^ L), ← mul_assoc x (val c),
              mul_assoc (x * val c * val b₀ ^ L), ← hinv (x * val c),
              ← mul_assoc (x * val c), ← mul_assoc x (val c)]
            exact ih (x * val c) z
          · have hce : enc c = [c] := by simp [enc, hk]
            rw [hce]
            simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
            rw [← mul_assoc x (val c), ← mul_assoc x (val c)]
            exact ih (x * val c) z
          · have hce : enc c = [c] := by simp [enc, hk]
            rw [hce]
            simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
            rw [← mul_assoc x (val c), ← mul_assoc x (val c)]
            exact ih (x * val c) z
      simpa using hwalk 1 1
  · exact M.isRegular_of_forall_kind_ne_ret fun a ha => hret ⟨a, ha⟩

end Language
