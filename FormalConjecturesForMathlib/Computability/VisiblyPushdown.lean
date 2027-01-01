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

end Language
