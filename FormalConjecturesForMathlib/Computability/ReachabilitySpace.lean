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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Savitch's Theorem (`NL ⊆ SPACE(log² n)`) and Immerman–Szelepcsényi (`NL = coNL`)

This file formalizes two foundational theorems on space-bounded graph reachability for finite
directed graphs `Digraph n` on vertex set `Fin n`:

1. **Finite Directed Graphs & Bounded-Length Reachability**:
   - `Digraph n`, `ReachableIn G k u v` (directed path of length `≤ k`), `Reachable G u v`.
   - `reachable_iff_reachableIn_pred`: every reachable pair is connected by a path of length
     `≤ n - 1` (by pigeonhole / reachability-ball saturation).
   - `reachBall G d s` and `reachCount G d s`.

2. **Savitch's (1970) Recursive Middle-Vertex Reachability (`O(log² n)` Space)**:
   - `savitchReach G k u v`: recursive middle-vertex reachability check for paths of length `≤ 2 ^ k`.
   - `savitchReach_iff`: `savitchReach G k u v = true ↔ ReachableIn G (2 ^ k) u v`.
   - `savitchReach_complete`: `savitchReach G (Nat.clog 2 n) u v = true ↔ Reachable G u v`.
   - Explicit bounded-stack iterative evaluator `savitchEval` built from `SavitchFrame n`,
     `SavitchControl n`, `SavitchState n`, and single-step transition `savitchStep`:
     - `savitchEval_eq_savitchReach`: exact agreement with `savitchReach`.
     - `savitchRun_stack_length_le`: every intermediate execution state has stack depth `≤ k`.
     - `card_savitchFrame_le_two_pow` and `savitch_space_bits_le`: stack depth `≤ Nat.clog 2 n + 1`,
       each frame fits in `3 * Nat.clog 2 n + 1` bits (`3` vertex indices + `1` phase bit),
       giving total deterministic workspace `O((log n)²)` bits.

3. **Immerman–Szelepcsényi (1987/1988) Inductive Counting (`NL = coNL`)**:
   - `PathCert n d` and on-the-fly path verifier `verifyPath`.
   - `NonMemCert n d` and `verifyNonMem`, with `verifyNonMem_sound`, `verifyNonMem_complete`,
     and `verifyNonMem_iff`: when `c_d = reachCount G d s`, existence of a valid non-membership
     certificate is equivalent to `v ∉ reachBall G (d + 1) s`.
   - `NextCountCert n d` and `verifyNextCount`, with `verifyNextCount_iff`: when
     `c_d = reachCount G d s`, existence of a valid step certificate is equivalent to
     `c_next = reachCount G (d + 1) s`.
   - `UnreachCert n` and `verifyUnreach`, with `immerman_szelepcsenyi_unreach_iff`:
     `¬ Reachable G s t ↔ ∃ cert, verifyUnreach G s t cert = true`.
   - One-way read-once streaming verifier `ISStreamState n` reading `List (ISToken n)` one token at
     a time:
     - `isStream_sound_and_complete`:
       `¬ Reachable G s t ↔ ∃ stream, isStreamAccepts G s t stream = true`.
     - `card_isStreamState_le_poly` and `clog_card_isStreamState_le`:
       `Fintype.card (ISStreamState n) ≤ 8 * (n + 1) ^ 8`, proving genuine `O(log n)` bits of
       nondeterministic workspace.

*References:*
- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*,
  J. Comput. Syst. Sci. 4 (1970), 177–192.
- N. Immerman, *Nondeterministic space is closed under complementation*,
  SIAM J. Comput. 17 (1988), 935–938.
- R. Szelepcsényi, *The method of forced enumeration for nondeterministic automata*,
  Acta Inform. 26 (1988), 279–284.
-/

@[expose] public section

namespace ComplexityTheory

/-! ## Section 1: Finite Directed Graphs and Bounded-Length Reachability -/

/-- A finite directed graph on `n` vertices `Fin n`, represented by its Boolean adjacency matrix. -/
structure Digraph (n : ℕ) : Type where
  /-- `adj u v = true` iff there is a directed edge from `u` to `v`. -/
  adj : Fin n → Fin n → Bool

/-- `ReachableIn G k u v` holds iff `v` is reachable from `u` in `G` by a directed path of length
at most `k`. -/
def ReachableIn {n : ℕ} (G : Digraph n) : ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ReachableIn G k u v ∨ ∃ w : Fin n, ReachableIn G k u w ∧ G.adj w v = true

instance instDecidableReachableIn {n : ℕ} (G : Digraph n) :
    ∀ (k : ℕ) (u v : Fin n), Decidable (ReachableIn G k u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | k + 1, u, v =>
    letI := instDecidableReachableIn G k
    inferInstanceAs (Decidable (ReachableIn G k u v ∨ ∃ w : Fin n, ReachableIn G k u w ∧ G.adj w v = true))

/-- `Reachable G u v` holds iff `v` is reachable from `u` in `G` by a directed path of some finite
length. -/
def Reachable {n : ℕ} (G : Digraph n) (u v : Fin n) : Prop :=
  ∃ k : ℕ, ReachableIn G k u v

lemma reachableIn_refl {n : ℕ} (G : Digraph n) (u : Fin n) :
    ∀ k : ℕ, ReachableIn G k u u
  | 0 => rfl
  | k + 1 => Or.inl (reachableIn_refl G u k)

lemma reachableIn_succ {n : ℕ} {G : Digraph n} {k : ℕ} {u v : Fin n}
    (h : ReachableIn G k u v) : ReachableIn G (k + 1) u v :=
  Or.inl h

lemma reachableIn_mono {n : ℕ} {G : Digraph n} {k₁ k₂ : ℕ} {u v : Fin n}
    (hle : k₁ ≤ k₂) (h : ReachableIn G k₁ u v) : ReachableIn G k₂ u v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

lemma reachableIn_one_iff {n : ℕ} (G : Digraph n) (u v : Fin n) :
    ReachableIn G 1 u v ↔ u = v ∨ G.adj u v = true := by
  constructor
  · rintro (h | ⟨w, hw, hadj⟩)
    · exact Or.inl h
    · exact Or.inr (hw ▸ hadj)
  · rintro (rfl | hadj)
    · exact Or.inl rfl
    · exact Or.inr ⟨u, rfl, hadj⟩

lemma reachableIn_succ_iff {n : ℕ} (G : Digraph n) (k : ℕ) (u v : Fin n) :
    ReachableIn G (k + 1) u v ↔
      ∃ w : Fin n, ReachableIn G k u w ∧ (w = v ∨ G.adj w v = true) := by
  constructor
  · rintro (h | ⟨w, hw, hadj⟩)
    · exact ⟨v, h, Or.inl rfl⟩
    · exact ⟨w, hw, Or.inr hadj⟩
  · rintro ⟨w, hw, rfl | hadj⟩
    · exact Or.inl hw
    · exact Or.inr ⟨w, hw, hadj⟩

lemma reachableIn_add_iff {n : ℕ} (G : Digraph n) (a b : ℕ) (u v : Fin n) :
    ReachableIn G (a + b) u v ↔ ∃ w : Fin n, ReachableIn G a u w ∧ ReachableIn G b w v := by
  induction b generalizing v with
  | zero =>
    constructor
    · intro h
      exact ⟨v, h, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw
  | succ b ih =>
    rw [← Nat.add_assoc]
    constructor
    · rintro (h | ⟨x, hx, hadj⟩)
      · obtain ⟨w, hw, hbv⟩ := (ih v).mp h
        exact ⟨w, hw, Or.inl hbv⟩
      · obtain ⟨w, hw, hbx⟩ := (ih x).mp hx
        exact ⟨w, hw, Or.inr ⟨x, hbx, hadj⟩⟩
    · rintro ⟨w, hw, hbv | ⟨x, hbx, hadj⟩⟩
      · exact Or.inl ((ih v).mpr ⟨w, hw, hbv⟩)
      · exact Or.inr ⟨x, (ih x).mpr ⟨w, hw, hbx⟩, hadj⟩

/-- The set of vertices reachable from `s` in `G` within `d` directed edges. -/
def reachBall {n : ℕ} (G : Digraph n) (d : ℕ) (s : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ReachableIn G d s v)

/-- The number of vertices reachable from `s` in `G` within `d` directed edges. -/
def reachCount {n : ℕ} (G : Digraph n) (d : ℕ) (s : Fin n) : ℕ :=
  (reachBall G d s).card

lemma mem_reachBall {n : ℕ} {G : Digraph n} {d : ℕ} {s v : Fin n} :
    v ∈ reachBall G d s ↔ ReachableIn G d s v := by
  simp [reachBall]

lemma reachBall_zero {n : ℕ} (G : Digraph n) (s : Fin n) :
    reachBall G 0 s = {s} := by
  ext v
  rw [mem_reachBall, Finset.mem_singleton]
  exact eq_comm

lemma reachCount_zero {n : ℕ} (G : Digraph n) (s : Fin n) :
    reachCount G 0 s = 1 := by
  simp [reachCount, reachBall_zero]

lemma reachBall_mono {n : ℕ} (G : Digraph n) (s : Fin n) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    reachBall G d₁ s ⊆ reachBall G d₂ s := by
  intro v hv
  exact mem_reachBall.mpr (reachableIn_mono h (mem_reachBall.mp hv))

lemma mem_reachBall_succ {n : ℕ} {G : Digraph n} {d : ℕ} {s v : Fin n} :
    v ∈ reachBall G (d + 1) s ↔
      ∃ u ∈ reachBall G d s, u = v ∨ G.adj u v = true := by
  simp [mem_reachBall, reachableIn_succ_iff]

lemma not_mem_reachBall_succ {n : ℕ} {G : Digraph n} {d : ℕ} {s v : Fin n} :
    v ∉ reachBall G (d + 1) s ↔
      ∀ u ∈ reachBall G d s, u ≠ v ∧ G.adj u v = false := by
  rw [mem_reachBall_succ]
  push Not
  constructor
  · intro h u hu
    obtain ⟨h1, h2⟩ := h u hu
    exact ⟨h1, Bool.eq_false_iff.mpr h2⟩
  · intro h u hu
    obtain ⟨h1, h2⟩ := h u hu
    exact ⟨h1, by simp [h2]⟩

lemma reachCount_le {n : ℕ} (G : Digraph n) (d : ℕ) (s : Fin n) :
    reachCount G d s ≤ n := by
  calc
    reachCount G d s = (reachBall G d s).card := rfl
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- Once the reachability ball stops growing at radius `d`, it remains constant for all larger
radii. -/
lemma reachBall_stable {n : ℕ} (G : Digraph n) (s : Fin n) {d : ℕ}
    (hstab : reachBall G d s = reachBall G (d + 1) s) :
    ∀ m : ℕ, reachBall G (d + m) s = reachBall G d s
  | 0 => rfl
  | m + 1 => by
    have ih := reachBall_stable G s hstab m
    ext v
    rw [← Nat.add_assoc, mem_reachBall_succ, ih, ← mem_reachBall_succ, ← hstab]

/-- Either the reachability ball stabilizes before radius `k`, or its cardinality is at least
`k + 1`. -/
lemma reachBall_stable_or_card_ge {n : ℕ} (G : Digraph n) (s : Fin n) :
    ∀ k : ℕ, (∃ d < k, reachBall G d s = reachBall G (d + 1) s) ∨ k + 1 ≤ (reachBall G k s).card
  | 0 => Or.inr (by simp [reachBall_zero])
  | k + 1 => by
    rcases reachBall_stable_or_card_ge G s k with ⟨d, hdk, hstab⟩ | hcard
    · exact Or.inl ⟨d, Nat.lt_succ_of_lt hdk, hstab⟩
    · by_cases heq : reachBall G k s = reachBall G (k + 1) s
      · exact Or.inl ⟨k, Nat.lt_succ_self k, heq⟩
      · right
        have hsub : reachBall G k s ⊂ reachBall G (k + 1) s :=
          ssubset_iff_subset_ne.mpr ⟨reachBall_mono G s (Nat.le_succ k), heq⟩
        have hlt := Finset.card_lt_card hsub
        omega

/-- **Simple Path Bound (Pigeonhole Principle)**: in a directed graph on `n` vertices, every
reachable vertex is reachable via a path of length at most `n - 1`. -/
theorem reachable_iff_reachableIn_pred {n : ℕ} (G : Digraph n) (u v : Fin n) :
    Reachable G u v ↔ ReachableIn G (n - 1) u v := by
  constructor
  · rintro ⟨k, hk⟩
    have hn : 0 < n := u.pos
    rcases reachBall_stable_or_card_ge G u (n - 1) with ⟨d, hdn, hstab⟩ | hcard
    · by_cases hkd : k ≤ d
      · exact reachableIn_mono (by omega) hk
      · have hmem : v ∈ reachBall G (d + (k - d)) u := by
          rw [Nat.add_sub_cancel' (by omega)]
          exact mem_reachBall.mpr hk
        rw [reachBall_stable G u hstab (k - d)] at hmem
        exact reachableIn_mono (by omega) (mem_reachBall.mp hmem)
    · have huniv : reachBall G (n - 1) u = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : (reachBall G (n - 1) u).card ≤ n := reachCount_le G (n - 1) u
        simp only [Fintype.card_fin]
        omega
      have hv : v ∈ reachBall G (n - 1) u := by simp [huniv]
      exact mem_reachBall.mp hv
  · intro h
    exact ⟨n - 1, h⟩

lemma reachable_iff_reachableIn_of_ge {n : ℕ} (G : Digraph n) (u v : Fin n) {d : ℕ}
    (hd : n - 1 ≤ d) : Reachable G u v ↔ ReachableIn G d u v := by
  constructor
  · intro h
    exact reachableIn_mono hd ((reachable_iff_reachableIn_pred G u v).mp h)
  · intro h
    exact ⟨d, h⟩

/-! ## Section 2: Savitch's (1970) Recursive Middle-Vertex Reachability (`O(log² n)` Space) -/

/-- Savitch's recursive middle-vertex reachability algorithm: `savitchReach G k u v` tests whether
`v` is reachable from `u` in `G` by a path of length at most `2 ^ k`. -/
def savitchReach {n : ℕ} (G : Digraph n) : ℕ → Fin n → Fin n → Bool
  | 0, u, v => u == v || G.adj u v
  | k + 1, u, v =>
    (List.finRange n).any (fun w => savitchReach G k u w && savitchReach G k w v)

/-- Exact correctness of Savitch's recursion at depth `k`. -/
theorem savitchReach_iff {n : ℕ} (G : Digraph n) (k : ℕ) (u v : Fin n) :
    savitchReach G k u v = true ↔ ReachableIn G (2 ^ k) u v := by
  induction k generalizing u v with
  | zero =>
    simp [savitchReach, reachableIn_one_iff]
  | succ k ih =>
    simp only [savitchReach, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, ih]
    rw [pow_succ, mul_two, reachableIn_add_iff]

/-- Completeness of Savitch's algorithm at recursion depth `Nat.clog 2 n`. -/
theorem savitchReach_complete {n : ℕ} (G : Digraph n) (u v : Fin n) :
    savitchReach G (Nat.clog 2 n) u v = true ↔ Reachable G u v := by
  rw [savitchReach_iff]
  have hpow : n - 1 ≤ 2 ^ Nat.clog 2 n := by
    have h := Nat.le_pow_clog (by decide : 1 < 2) n
    omega
  exact (reachable_iff_reachableIn_of_ge G u v hpow).symm

/-! ### Explicit Bounded-Stack Iterative Evaluator for Savitch's Algorithm -/

/-- Which recursive subcall (`u → w` or `w → v`) a suspended Savitch call frame is awaiting. -/
inductive SavitchPhase : Type
  | left
  | right
  deriving DecidableEq, Repr

/-- A single call frame on the deterministic Savitch evaluation stack.
It stores three vertex indices `(u, v, nextW)` and one phase bit (`left`/`right`). -/
structure SavitchFrame (n : ℕ) : Type where
  /-- Source vertex of the suspended reachability query. -/
  u : Fin n
  /-- Target vertex of the suspended reachability query. -/
  v : Fin n
  /-- Current middle vertex candidate being tested. -/
  nextW : Fin n
  /-- Whether we are awaiting the left half (`u → nextW`) or the right half (`nextW → v`). -/
  phase : SavitchPhase
  deriving DecidableEq, Repr

instance instFintypeSavitchPhase : Fintype SavitchPhase :=
  Fintype.ofEquiv Bool
    { toFun := fun b => if b then .left else .right
      invFun := fun p => match p with | .left => true | .right => false
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro p; cases p <;> rfl }

/-- Equivalence between `SavitchFrame n` and `Fin n × Fin n × Fin n × SavitchPhase`. -/
def savitchFrameEquiv (n : ℕ) :
    SavitchFrame n ≃ Fin n × Fin n × Fin n × SavitchPhase where
  toFun f := (f.u, f.v, f.nextW, f.phase)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv f := by cases f; rfl
  right_inv x := by rcases x with ⟨u, v, w, p⟩; rfl

instance instFintypeSavitchFrame (n : ℕ) : Fintype (SavitchFrame n) :=
  Fintype.ofEquiv _ (savitchFrameEquiv n).symm

lemma card_savitchFrame (n : ℕ) :
    Fintype.card (SavitchFrame n) = 2 * n ^ 3 := by
  have hphase : Fintype.card SavitchPhase = 2 := by
    rw [Fintype.card_congr
      { toFun := fun p : SavitchPhase => match p with | .left => true | .right => false
        invFun := fun b => if b then .left else .right
        left_inv := by intro p; cases p <;> rfl
        right_inv := by intro b; cases b <;> rfl }]
    simp
  rw [Fintype.card_congr (savitchFrameEquiv n)]
  simp only [Fintype.card_prod, Fintype.card_fin, hphase]
  ring

/-- Control state of the iterative Savitch stack machine. -/
inductive SavitchControl (n : ℕ) : Type
  | call (level : ℕ) (u v : Fin n)
  | ret (level : ℕ) (res : Bool)
  | done (res : Bool)
  deriving DecidableEq, Repr

/-- Full configuration of the iterative Savitch stack machine: control state plus explicit frame
stack. -/
structure SavitchState (n : ℕ) : Type where
  /-- Current control action (calling, returning, or halted). -/
  control : SavitchControl n
  /-- Explicit call stack of suspended parent frames. -/
  stack : List (SavitchFrame n)
  deriving DecidableEq, Repr

/-- One deterministic transition step of the iterative Savitch stack machine. -/
def savitchStep {n : ℕ} (G : Digraph n) (st : SavitchState n) : SavitchState n :=
  match st.control with
  | .call 0 u v =>
    ⟨.ret 0 (u == v || G.adj u v), st.stack⟩
  | .call (j + 1) u v =>
    let w0 : Fin n := ⟨0, u.pos⟩
    ⟨.call j u w0, ⟨u, v, w0, .left⟩ :: st.stack⟩
  | .ret j res =>
    match st.stack with
    | [] => ⟨.done res, []⟩
    | f :: rest =>
      match f.phase with
      | .left =>
        if res then
          ⟨.call j f.nextW f.v, { f with phase := .right } :: rest⟩
        else if h : f.nextW.val + 1 < n then
          let w' : Fin n := ⟨f.nextW.val + 1, h⟩
          ⟨.call j f.u w', { f with nextW := w', phase := .left } :: rest⟩
        else
          ⟨.ret (j + 1) false, rest⟩
      | .right =>
        if res then
          ⟨.ret (j + 1) true, rest⟩
        else if h : f.nextW.val + 1 < n then
          let w' : Fin n := ⟨f.nextW.val + 1, h⟩
          ⟨.call j f.u w', { f with nextW := w', phase := .left } :: rest⟩
        else
          ⟨.ret (j + 1) false, rest⟩
  | .done res => ⟨.done res, st.stack⟩

/-- Iterate `savitchStep` for `steps` transitions. -/
def savitchRun {n : ℕ} (G : Digraph n) (steps : ℕ) (st : SavitchState n) : SavitchState n :=
  (savitchStep G)^[steps] st

lemma savitchRun_zero {n : ℕ} (G : Digraph n) (st : SavitchState n) :
    savitchRun G 0 st = st := rfl

lemma savitchRun_succ {n : ℕ} (G : Digraph n) (steps : ℕ) (st : SavitchState n) :
    savitchRun G (steps + 1) st = savitchRun G steps (savitchStep G st) :=
  Function.iterate_succ_apply (savitchStep G) steps st

lemma savitchRun_add {n : ℕ} (G : Digraph n) (a b : ℕ) (st : SavitchState n) :
    savitchRun G (a + b) st = savitchRun G b (savitchRun G a st) := by
  simpa [savitchRun, Nat.add_comm] using Function.iterate_add_apply (savitchStep G) b a st

lemma savitchRun_done {n : ℕ} (G : Digraph n) (steps : ℕ) (res : Bool)
    (stack : List (SavitchFrame n)) :
    savitchRun G steps ⟨.done res, stack⟩ = ⟨.done res, stack⟩ := by
  induction steps with
  | zero => rfl
  | succ steps ih => rw [savitchRun_succ]; exact ih

/-- Explicit step-count budget sufficient for `savitchRun` to complete a depth-`k` query on an
`n`-vertex digraph. -/
def savitchFuel (n : ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 + n * (2 * savitchFuel n k + 2)

/-- Explicit bounded-stack iterative evaluator for Savitch's algorithm. -/
def savitchEval {n : ℕ} (G : Digraph n) (k : ℕ) (u v : Fin n) : Bool :=
  match (savitchRun G (savitchFuel n k) ⟨.call k u v, []⟩).control with
  | .done res => res
  | _ => false

private def anyFrom {n : ℕ} (P : Fin n → Bool) (w : Fin n) : Bool :=
  (List.finRange n).any (fun x => decide (w.val ≤ x.val) && P x)

private lemma anyFrom_zero {n : ℕ} (P : Fin n → Bool) (hn : 0 < n) :
    anyFrom P ⟨0, hn⟩ = (List.finRange n).any P := by
  simp [anyFrom]

private lemma anyFrom_step {n : ℕ} (P : Fin n → Bool) (w : Fin n) (hw : w.val + 1 < n) :
    anyFrom P w = (P w || anyFrom P ⟨w.val + 1, hw⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyFrom, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hwx, hPx⟩
    rcases Nat.eq_or_lt_of_le hwx with heq | hlt
    · left
      have : x = w := Fin.ext heq.symm
      exact this ▸ hPx
    · right
      exact ⟨x, hlt, hPx⟩
  · rintro (hPw | ⟨x, hwx, hPx⟩)
    · exact ⟨w, le_rfl, hPw⟩
    · exact ⟨x, Nat.le_of_succ_le hwx, hPx⟩

private lemma anyFrom_last {n : ℕ} (P : Fin n → Bool) (w : Fin n) (hw : ¬ w.val + 1 < n) :
    anyFrom P w = P w := by
  apply Bool.eq_iff_iff.mpr
  simp only [anyFrom, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨x, hwx, hPx⟩
    have hxw : x = w := Fin.ext (by omega)
    exact hxw ▸ hPx
  · intro hPw
    exact ⟨w, le_rfl, hPw⟩

/-- Exact simulation and stack-depth invariant for a single depth-`k` call in `savitchRun`. -/
lemma savitchRun_call_spec {n : ℕ} (G : Digraph n) (k : ℕ) :
    ∀ (u v : Fin n) (stack : List (SavitchFrame n)),
      ∃ T : ℕ,
        T + 1 ≤ savitchFuel n k ∧
        savitchRun G T ⟨.call k u v, stack⟩ = ⟨.ret k (savitchReach G k u v), stack⟩ ∧
        ∀ t ≤ T, (savitchRun G t ⟨.call k u v, stack⟩).stack.length ≤ stack.length + k := by
  induction k with
  | zero =>
    intro u v stack
    refine ⟨1, by simp [savitchFuel], rfl, ?_⟩
    intro t ht
    cases t with
    | zero => simp [savitchRun]
    | succ t =>
      have ht0 : t = 0 := by omega
      subst ht0
      simp [savitchRun, savitchStep]
  | succ k ih =>
    -- Inner loop induction on `rem = n - 1 - w.val`.
    have inner :
        ∀ (rem : ℕ) (u v w : Fin n) (stack : List (SavitchFrame n)),
          n - 1 - w.val = rem →
          ∃ T : ℕ,
            T ≤ (rem + 1) * (2 * savitchFuel n k + 2) ∧
            savitchRun G T ⟨.call k u w, ⟨u, v, w, .left⟩ :: stack⟩ =
              ⟨.ret (k + 1) (anyFrom (fun x => savitchReach G k u x && savitchReach G k x v) w),
                stack⟩ ∧
            ∀ t ≤ T,
              (savitchRun G t ⟨.call k u w, ⟨u, v, w, .left⟩ :: stack⟩).stack.length ≤
                stack.length + (k + 1) := by
      intro rem
      induction rem with
      | zero =>
        intro u v w stack hrem
        have hlast : ¬ w.val + 1 < n := by omega
        obtain ⟨T₁, hT₁le, hT₁run, hT₁stk⟩ := ih u w (⟨u, v, w, .left⟩ :: stack)
        cases hL : savitchReach G k u w
        · refine ⟨T₁ + 1, ?_, ?_, ?_⟩
          · omega
          · rw [savitchRun_add, hT₁run, savitchRun_succ, savitchRun_zero]
            simp [savitchStep, hlast, anyFrom_last, hL]
          · intro t ht
            by_cases ht1 : t ≤ T₁
            · have h := hT₁stk t ht1
              simp only [List.length_cons] at h
              omega
            · have hteq : t = T₁ + 1 := by omega
              subst hteq
              rw [savitchRun_add, hT₁run, savitchRun_succ, savitchRun_zero]
              simp [savitchStep, hlast, hL]
        · obtain ⟨T₂, hT₂le, hT₂run, hT₂stk⟩ := ih w v (⟨u, v, w, .right⟩ :: stack)
          have hstep1 : savitchRun G (T₁ + 1) ⟨.call k u w, ⟨u, v, w, .left⟩ :: stack⟩ =
              ⟨.call k w v, ⟨u, v, w, .right⟩ :: stack⟩ := by
            rw [savitchRun_add, hT₁run, savitchRun_succ, savitchRun_zero]
            simp [savitchStep, hL]
          refine ⟨T₁ + 1 + T₂ + 1, ?_, ?_, ?_⟩
          · omega
          · rw [savitchRun_add, savitchRun_add, hstep1, hT₂run, savitchRun_succ, savitchRun_zero]
            cases hR : savitchReach G k w v <;>
              simp [savitchStep, hlast, anyFrom_last, hL, hR]
          · intro t ht
            by_cases ht1 : t ≤ T₁
            · have h := hT₁stk t ht1
              simp only [List.length_cons] at h
              omega
            · by_cases ht2 : t ≤ T₁ + 1 + T₂
              · have hsub : t = T₁ + 1 + (t - (T₁ + 1)) := by omega
                rw [hsub, savitchRun_add, hstep1]
                have h := hT₂stk (t - (T₁ + 1)) (by omega)
                simp only [List.length_cons] at h
                omega
              · have hteq : t = T₁ + 1 + T₂ + 1 := by omega
                subst hteq
                rw [savitchRun_add, savitchRun_add, hstep1, hT₂run, savitchRun_succ, savitchRun_zero]
                cases hR : savitchReach G k w v <;> simp [savitchStep, hlast]
      | succ rem ihrem =>
        intro u v w stack hrem
        have hlt : w.val + 1 < n := by omega
        let w' : Fin n := ⟨w.val + 1, hlt⟩
        have hrem' : n - 1 - w'.val = rem := by simp [w']; omega
        obtain ⟨T₁, hT₁le, hT₁run, hT₁stk⟩ := ih u w (⟨u, v, w, .left⟩ :: stack)
        obtain ⟨T₃, hT₃le, hT₃run, hT₃stk⟩ := ihrem u v w' stack hrem'
        cases hL : savitchReach G k u w
        · have hstep1 : savitchRun G (T₁ + 1) ⟨.call k u w, ⟨u, v, w, .left⟩ :: stack⟩ =
              ⟨.call k u w', ⟨u, v, w', .left⟩ :: stack⟩ := by
            rw [savitchRun_add, hT₁run, savitchRun_succ, savitchRun_zero]
            simp [savitchStep, hL, hlt, w']
          refine ⟨T₁ + 1 + T₃, ?_, ?_, ?_⟩
          · have hmul : (rem + 1 + 1) * (2 * savitchFuel n k + 2) =
                (rem + 1) * (2 * savitchFuel n k + 2) + (2 * savitchFuel n k + 2) := by ring
            omega
          · rw [savitchRun_add, hstep1, hT₃run]
            simp [anyFrom_step _ w hlt, hL, w']
          · intro t ht
            by_cases ht1 : t ≤ T₁
            · have h := hT₁stk t ht1
              simp only [List.length_cons] at h
              omega
            · have hsub : t = T₁ + 1 + (t - (T₁ + 1)) := by omega
              rw [hsub, savitchRun_add, hstep1]
              exact hT₃stk (t - (T₁ + 1)) (by omega)
        · obtain ⟨T₂, hT₂le, hT₂run, hT₂stk⟩ := ih w v (⟨u, v, w, .right⟩ :: stack)
          have hstep1 : savitchRun G (T₁ + 1) ⟨.call k u w, ⟨u, v, w, .left⟩ :: stack⟩ =
              ⟨.call k w v, ⟨u, v, w, .right⟩ :: stack⟩ := by
            rw [savitchRun_add, hT₁run, savitchRun_succ, savitchRun_zero]
            simp [savitchStep, hL]
          cases hR : savitchReach G k w v
          · have hstep2 : savitchRun G (T₁ + 1 + T₂ + 1)
                ⟨.call k u w, ⟨u, v, w, .left⟩ :: stack⟩ =
                ⟨.call k u w', ⟨u, v, w', .left⟩ :: stack⟩ := by
              rw [savitchRun_add, savitchRun_add, hstep1, hT₂run, savitchRun_succ, savitchRun_zero]
              simp [savitchStep, hR, hlt, w']
            refine ⟨T₁ + 1 + T₂ + 1 + T₃, ?_, ?_, ?_⟩
            · have hmul : (rem + 1 + 1) * (2 * savitchFuel n k + 2) =
                  (rem + 1) * (2 * savitchFuel n k + 2) + (2 * savitchFuel n k + 2) := by ring
              omega
            · rw [savitchRun_add, hstep2, hT₃run]
              simp [anyFrom_step _ w hlt, hL, hR, w']
            · intro t ht
              by_cases ht1 : t ≤ T₁
              · have h := hT₁stk t ht1
                simp only [List.length_cons] at h
                omega
              · by_cases ht2 : t ≤ T₁ + 1 + T₂
                · have hsub : t = T₁ + 1 + (t - (T₁ + 1)) := by omega
                  rw [hsub, savitchRun_add, hstep1]
                  have h := hT₂stk (t - (T₁ + 1)) (by omega)
                  simp only [List.length_cons] at h
                  omega
                · have hsub : t = T₁ + 1 + T₂ + 1 + (t - (T₁ + 1 + T₂ + 1)) := by omega
                  rw [hsub, savitchRun_add, hstep2]
                  exact hT₃stk (t - (T₁ + 1 + T₂ + 1)) (by omega)
          · refine ⟨T₁ + 1 + T₂ + 1, ?_, ?_, ?_⟩
            · have hmul : (rem + 1 + 1) * (2 * savitchFuel n k + 2) =
                  (rem + 1) * (2 * savitchFuel n k + 2) + (2 * savitchFuel n k + 2) := by ring
              omega
            · rw [savitchRun_add, savitchRun_add, hstep1, hT₂run, savitchRun_succ, savitchRun_zero]
              simp [savitchStep, hR, anyFrom_step _ w hlt, hL]
            · intro t ht
              by_cases ht1 : t ≤ T₁
              · have h := hT₁stk t ht1
                simp only [List.length_cons] at h
                omega
              · by_cases ht2 : t ≤ T₁ + 1 + T₂
                · have hsub : t = T₁ + 1 + (t - (T₁ + 1)) := by omega
                  rw [hsub, savitchRun_add, hstep1]
                  have h := hT₂stk (t - (T₁ + 1)) (by omega)
                  simp only [List.length_cons] at h
                  omega
                · have hteq : t = T₁ + 1 + T₂ + 1 := by omega
                  subst hteq
                  rw [savitchRun_add, savitchRun_add, hstep1, hT₂run, savitchRun_succ,
                    savitchRun_zero]
                  simp [savitchStep, hR]
    intro u v stack
    let w0 : Fin n := ⟨0, u.pos⟩
    obtain ⟨T, hTle, hTrun, hTstk⟩ := inner (n - 1) u v w0 stack (by simp [w0])
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel u.pos
    refine ⟨1 + T, ?_, ?_, ?_⟩
    · rw [hn1] at hTle
      simp only [savitchFuel]
      omega
    · rw [savitchRun_add, savitchRun_succ, savitchRun_zero]
      simp only [savitchStep]
      rw [hTrun, anyFrom_zero _ u.pos]
      rfl
    · intro t ht
      cases t with
      | zero => simp [savitchRun]
      | succ t =>
        rw [savitchRun_succ]
        simp only [savitchStep]
        exact hTstk t (by omega)

/-- Exact agreement between the explicit bounded-stack iterative evaluator `savitchEval` and the
recursive specification `savitchReach`. -/
theorem savitchEval_eq_savitchReach {n : ℕ} (G : Digraph n) (k : ℕ) (u v : Fin n) :
    savitchEval G k u v = savitchReach G k u v := by
  obtain ⟨T, hTle, hTrun, _⟩ := savitchRun_call_spec G k u v []
  have hfuel : savitchFuel n k = T + 1 + (savitchFuel n k - (T + 1)) := by omega
  unfold savitchEval
  rw [hfuel, savitchRun_add, savitchRun_add, hTrun, savitchRun_succ, savitchRun_zero]
  simp [savitchStep, savitchRun_done]

/-- Completeness of the iterative Savitch stack machine at depth `Nat.clog 2 n`. -/
theorem savitchEval_complete {n : ℕ} (G : Digraph n) (u v : Fin n) :
    savitchEval G (Nat.clog 2 n) u v = true ↔ Reachable G u v := by
  rw [savitchEval_eq_savitchReach, savitchReach_complete]

/-- **Savitch Stack-Depth Invariant**: starting from an empty stack at depth `k`, every step `t`
of the iterative Savitch machine keeps at most `k` suspended frames on the stack (hence at most
`k + 1` frames including the active query). -/
theorem savitchRun_stack_length_le {n : ℕ} (G : Digraph n) (k : ℕ) (u v : Fin n) (t : ℕ) :
    (savitchRun G t ⟨.call k u v, []⟩).stack.length ≤ k := by
  obtain ⟨T, _, hTrun, hTstk⟩ := savitchRun_call_spec G k u v []
  by_cases ht : t ≤ T
  · simpa using hTstk t ht
  · have hsub : t = T + 1 + (t - (T + 1)) := by omega
    rw [hsub, savitchRun_add, savitchRun_add, hTrun, savitchRun_succ, savitchRun_zero]
    simp [savitchStep, savitchRun_done]

/-- Number of bits required to represent a single `SavitchFrame n`: `3` vertex indices of
`Nat.clog 2 n` bits each plus `1` phase bit. -/
def savitchFrameBits (n : ℕ) : ℕ :=
  3 * Nat.clog 2 n + 1

/-- Total deterministic workspace in bits for depth-`k` Savitch evaluation: at most `k + 1` frames
(stack of depth `≤ k` plus active frame), each occupying `savitchFrameBits n` bits. -/
def savitchSpaceBits (n k : ℕ) : ℕ :=
  (k + 1) * savitchFrameBits n

/-- Every `SavitchFrame n` is uniquely encoded in `3 * Nat.clog 2 n + 1` bits. -/
theorem card_savitchFrame_le_two_pow (n : ℕ) :
    Fintype.card (SavitchFrame n) ≤ 2 ^ savitchFrameBits n := by
  rw [card_savitchFrame, savitchFrameBits]
  have hlog : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide : 1 < 2) n
  have hcube : n ^ 3 ≤ (2 ^ Nat.clog 2 n) ^ 3 := Nat.pow_le_pow_left hlog 3
  calc
    2 * n ^ 3 ≤ 2 * (2 ^ Nat.clog 2 n) ^ 3 := Nat.mul_le_mul_left 2 hcube
    _ = 2 ^ (3 * Nat.clog 2 n + 1) := by
      rw [← pow_mul, mul_comm (Nat.clog 2 n) 3, pow_succ']

/-- **Savitch `O(log² n)` Space Bound**: at depth `k = Nat.clog 2 n`, every step maintains stack
depth `≤ Nat.clog 2 n + 1`, each frame fits in `3 * Nat.clog 2 n + 1` bits, and total workspace
is bounded by `4 * (Nat.clog 2 n + 1) ^ 2` bits. -/
theorem savitch_space_bits_le {n : ℕ} (G : Digraph n) (u v : Fin n) :
    (∀ t : ℕ, (savitchRun G t ⟨.call (Nat.clog 2 n) u v, []⟩).stack.length + 1 ≤
        Nat.clog 2 n + 1) ∧
    Fintype.card (SavitchFrame n) ≤ 2 ^ savitchFrameBits n ∧
    savitchSpaceBits n (Nat.clog 2 n) ≤ 4 * (Nat.clog 2 n + 1) ^ 2 := by
  refine ⟨fun t => Nat.add_le_add_right (savitchRun_stack_length_le G (Nat.clog 2 n) u v t) 1,
    card_savitchFrame_le_two_pow n, ?_⟩
  unfold savitchSpaceBits savitchFrameBits
  nlinarith

/-! ## Section 3: Immerman–Szelepcsényi (1987/1988) Inductive Counting (`NL = coNL`) -/

/-! ### Part 3.1: On-the-Fly Path Certificates -/

/-- A witness for a directed path of length at most `d` in an `n`-vertex digraph, listing the
sequence of vertices visited after the source vertex. -/
structure PathCert (n d : ℕ) : Type where
  /-- Sequence of vertices visited along the path after the starting vertex. -/
  steps : List (Fin n)
  deriving DecidableEq, Repr

/-- On-the-fly path verification tracking only the current vertex `cur` and remaining step budget
`rem`. -/
def verifyPathAux {n : ℕ} (G : Digraph n) (t : Fin n) : Fin n → ℕ → List (Fin n) → Bool
  | cur, _, [] => cur == t
  | _, 0, _ :: _ => false
  | cur, rem + 1, nxt :: rest => G.adj cur nxt && verifyPathAux G t nxt rem rest

/-- Verify that `cert` witnesses a directed path in `G` from `s` to `t` of length at most `d`. -/
def verifyPath {n : ℕ} (G : Digraph n) (s t : Fin n) (d : ℕ) (cert : PathCert n d) : Bool :=
  verifyPathAux G t s d cert.steps

lemma verifyPathAux_sound {n : ℕ} (G : Digraph n) (t : Fin n) :
    ∀ (steps : List (Fin n)) (cur : Fin n) (rem : ℕ),
      verifyPathAux G t cur rem steps = true → ReachableIn G rem cur t
  | [], cur, rem, h => by
    simp only [verifyPathAux, beq_iff_eq] at h
    subst h
    exact reachableIn_refl G cur rem
  | _ :: _, _, 0, h => by simp [verifyPathAux] at h
  | nxt :: rest, cur, rem + 1, h => by
    simp only [verifyPathAux, Bool.and_eq_true] at h
    have h1 : ReachableIn G 1 cur nxt := (reachableIn_one_iff G cur nxt).mpr (Or.inr h.1)
    have h2 : ReachableIn G rem nxt t := verifyPathAux_sound G t rest nxt rem h.2
    rw [Nat.add_comm]
    exact (reachableIn_add_iff G 1 rem cur t).mpr ⟨nxt, h1, h2⟩

lemma verifyPathAux_mono {n : ℕ} (G : Digraph n) (t : Fin n) :
    ∀ (steps : List (Fin n)) (cur : Fin n) {r₁ r₂ : ℕ},
      r₁ ≤ r₂ → verifyPathAux G t cur r₁ steps = true → verifyPathAux G t cur r₂ steps = true
  | [], _, _, _, _, h => by simpa [verifyPathAux] using h
  | _ :: _, _, 0, _, _, h => by simp [verifyPathAux] at h
  | nxt :: rest, cur, r₁ + 1, r₂, hle, h => by
    cases r₂ with
    | zero => omega
    | succ r₂ =>
      simp only [verifyPathAux, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, verifyPathAux_mono G t rest nxt (Nat.le_of_succ_le_succ hle) h.2⟩

lemma verifyPathAux_append_singleton {n : ℕ} (G : Digraph n) :
    ∀ (steps : List (Fin n)) (cur w t : Fin n) (rem : ℕ),
      verifyPathAux G w cur rem steps = true →
      G.adj w t = true →
      verifyPathAux G t cur (rem + 1) (steps ++ [t]) = true
  | [], cur, w, t, rem, h, hadj => by
    simp only [verifyPathAux, beq_iff_eq] at h
    subst h
    simp [verifyPathAux, hadj]
  | _ :: _, _, _, _, 0, h, _ => by simp [verifyPathAux] at h
  | nxt :: rest, cur, w, t, rem + 1, h, hadj => by
    simp only [verifyPathAux, Bool.and_eq_true] at h
    simp only [List.cons_append, verifyPathAux, Bool.and_eq_true]
    exact ⟨h.1, verifyPathAux_append_singleton G rest nxt w t rem h.2 hadj⟩

/-- Constructive search for a path witness of length `≤ d` from `s` to `t`. -/
def findPathSteps {n : ℕ} (G : Digraph n) (s : Fin n) : ℕ → Fin n → Option (List (Fin n))
  | 0, t => if s == t then some [] else none
  | d + 1, t =>
    match findPathSteps G s d t with
    | some p => some p
    | none =>
      match (List.finRange n).find? (fun w => (findPathSteps G s d w).isSome && G.adj w t) with
      | some w => (findPathSteps G s d w).map (fun p => p ++ [t])
      | none => none

lemma findPathSteps_spec {n : ℕ} (G : Digraph n) (s : Fin n) :
    ∀ (d : ℕ) (t : Fin n),
      (∀ p, findPathSteps G s d t = some p → verifyPathAux G t s d p = true) ∧
      (ReachableIn G d s t → (findPathSteps G s d t).isSome = true)
  | 0, t => by
    constructor
    · intro p hp
      simp only [findPathSteps] at hp
      split at hp <;> simp_all [verifyPathAux]
    · intro h
      have hst : s = t := h
      simp [findPathSteps, hst]
  | d + 1, t => by
    have ih := findPathSteps_spec G s d
    constructor
    · intro p hp
      simp only [findPathSteps] at hp
      cases hprev : findPathSteps G s d t with
      | some q =>
        rw [hprev] at hp
        injection hp with hqp
        subst hqp
        exact verifyPathAux_mono G t q s (Nat.le_succ d) ((ih t).1 q hprev)
      | none =>
        rw [hprev] at hp
        cases hfind :
            (List.finRange n).find? (fun w => (findPathSteps G s d w).isSome && G.adj w t) with
        | none => simp [hfind] at hp
        | some w =>
          rw [hfind] at hp
          dsimp only at hp
          have hmem := List.find?_some hfind
          simp only [Bool.and_eq_true] at hmem
          cases hpw : findPathSteps G s d w with
          | none => simp [hpw] at hp
          | some q =>
            rw [hpw] at hp
            simp only [Option.map_some, Option.some.injEq] at hp
            subst hp
            exact verifyPathAux_append_singleton G q s w t d ((ih w).1 q hpw) hmem.2
    · intro h
      simp only [findPathSteps]
      cases hprev : findPathSteps G s d t with
      | some q => rfl
      | none =>
        rcases h with hd | ⟨w, hw, hadj⟩
        · have hs := (ih t).2 hd
          simp [hprev] at hs
        · have hsome : (findPathSteps G s d w).isSome = true := (ih w).2 hw
          have hex : ∃ w' ∈ List.finRange n,
              ((findPathSteps G s d w').isSome && G.adj w' t) = true :=
            ⟨w, List.mem_finRange w, by simp [hsome, hadj]⟩
          obtain ⟨w', hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
          rw [hfind]
          have hw' := List.find?_some hfind
          simp only [Bool.and_eq_true] at hw'
          simp [hw'.1]

lemma verifyPath_iff {n : ℕ} (G : Digraph n) (s t : Fin n) (d : ℕ) :
    (∃ cert : PathCert n d, verifyPath G s t d cert = true) ↔ ReachableIn G d s t := by
  constructor
  · rintro ⟨cert, hcert⟩
    exact verifyPathAux_sound G t cert.steps s d hcert
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((findPathSteps_spec G s d t).2 h)
    exact ⟨⟨p⟩, (findPathSteps_spec G s d t).1 p hp⟩

/-! ### Part 3.2: Non-Membership Certificate (`v ∉ reachBall G (d + 1) s`) -/

/-- Certificate proving `v ∉ reachBall G (d + 1) s` given the exact count `c_d = reachCount G d s`.
Iterates `u = 0, 1, ..., n - 1` in strictly increasing order, either skipping `u` (`none`) or
supplying a length-`≤ d` path from `s` to `u` (`some p`). -/
structure NonMemCert (n d : ℕ) : Type where
  /-- For each vertex `u`, either skip `u` (`none`) or certify `u ∈ reachBall G d s` (`some p`). -/
  entries : Fin n → Option (PathCert n d)

/-- Loop over a list of vertices `us` in order, checking every certified vertex `u` has a valid
length-`≤ d` path from `s` and satisfies `u ≠ v ∧ !G.adj u v`, while counting certified vertices. -/
def verifyNonMemLoop {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) (v : Fin n)
    (entries : Fin n → Option (PathCert n d)) : List (Fin n) → ℕ → Option ℕ
  | [], seen => some seen
  | u :: us, seen =>
    match entries u with
    | none => verifyNonMemLoop G s d v entries us seen
    | some p =>
      if verifyPath G s u d p && (u != v) && !G.adj u v then
        verifyNonMemLoop G s d v entries us (seen + 1)
      else
        none

/-- Verify a non-membership certificate `cert` for `v ∉ reachBall G (d + 1) s` given claimed count
`c_d`. -/
def verifyNonMem {n : ℕ} (G : Digraph n) (s : Fin n) (d c_d : ℕ) (v : Fin n)
    (cert : NonMemCert n d) : Bool :=
  match verifyNonMemLoop G s d v cert.entries (List.finRange n) 0 with
  | some seen => seen == c_d
  | none => false

private lemma verifyNonMemLoop_eq_some_iff {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) (v : Fin n)
    (entries : Fin n → Option (PathCert n d)) :
    ∀ (us : List (Fin n)) (seen final : ℕ),
      verifyNonMemLoop G s d v entries us seen = some final ↔
        (∀ u ∈ us, ∀ p, entries u = some p →
          verifyPath G s u d p = true ∧ u ≠ v ∧ G.adj u v = false) ∧
        final = seen + (us.filter (fun u => (entries u).isSome)).length
  | [], seen, final => by
    simp only [verifyNonMemLoop, Option.some.injEq, List.not_mem_nil, false_implies,
      implies_true, List.filter_nil, List.length_nil, Nat.add_zero, true_and]
    exact eq_comm
  | u :: us, seen, final => by
    simp only [verifyNonMemLoop, List.filter_cons]
    cases hu : entries u with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        verifyNonMemLoop_eq_some_iff G s d v entries us seen final]
      constructor
      · rintro ⟨hall, hfin⟩
        refine ⟨?_, hfin⟩
        intro x hx p hp
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [hu] at hp
        · exact hall x hx' p hp
      · rintro ⟨hall, hfin⟩
        exact ⟨fun x hx => hall x (List.mem_cons_of_mem u hx), hfin⟩
    | some p =>
      simp only [Option.isSome_some, ↓reduceIte, List.length_cons]
      by_cases hchk : (verifyPath G s u d p && (u != v) && !G.adj u v) = true
      · rw [if_pos hchk, verifyNonMemLoop_eq_some_iff G s d v entries us (seen + 1) final]
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hchk
        constructor
        · rintro ⟨hall, hfin⟩
          refine ⟨?_, by omega⟩
          intro x hx q hq
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hu] at hq
            injection hq with hpq
            subst hpq
            exact ⟨hchk.1.1, hchk.1.2, hchk.2⟩
          · exact hall x hx' q hq
        · rintro ⟨hall, hfin⟩
          exact ⟨fun x hx => hall x (List.mem_cons_of_mem u hx), by omega⟩
      · rw [if_neg hchk]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hall _
        have h := hall u (List.mem_cons_self ..) p hu
        apply hchk
        simp [h.1, h.2.1, h.2.2]

private lemma length_filter_finRange {n : ℕ} (P : Fin n → Bool) :
    ((List.finRange n).filter P).length = (Finset.univ.filter (fun u : Fin n => P u = true)).card := by
  have hnodup : ((List.finRange n).filter P).Nodup := (List.nodup_finRange n).filter P
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext u
  simp

/-- **Soundness of Non-Membership Certification**: if `c_d = reachCount G d s` and `cert` passes
`verifyNonMem`, then `v ∉ reachBall G (d + 1) s`. -/
theorem verifyNonMem_sound {n : ℕ} {G : Digraph n} {s v : Fin n} {d c_d : ℕ}
    {cert : NonMemCert n d} (hc : c_d = reachCount G d s)
    (hver : verifyNonMem G s d c_d v cert = true) :
    v ∉ reachBall G (d + 1) s := by
  unfold verifyNonMem at hver
  cases hloop : verifyNonMemLoop G s d v cert.entries (List.finRange n) 0 with
  | none => simp [hloop] at hver
  | some seen =>
    rw [hloop] at hver
    have hseen : seen = c_d := beq_iff_eq.mp hver
    obtain ⟨hall, hfin⟩ :=
      (verifyNonMemLoop_eq_some_iff G s d v cert.entries (List.finRange n) 0 seen).mp hloop
    let S : Finset (Fin n) := Finset.univ.filter (fun u => (cert.entries u).isSome = true)
    have hSsub : S ⊆ reachBall G d s := by
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
      have h := hall u (List.mem_finRange u) p hp
      exact mem_reachBall.mpr (verifyPathAux_sound G u p.steps s d h.1)
    have hScard : S.card = (reachBall G d s).card := by
      rw [← length_filter_finRange (fun u => (cert.entries u).isSome)]
      change ((List.finRange n).filter (fun u => (cert.entries u).isSome)).length =
        reachCount G d s
      omega
    have hSeq : S = reachBall G d s :=
      Finset.eq_of_subset_of_card_le hSsub (by omega)
    rw [not_mem_reachBall_succ]
    intro u hu
    rw [← hSeq] at hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
    have h := hall u (List.mem_finRange u) p hp
    exact h.2

/-- Constructive non-membership certificate builder for `v ∉ reachBall G (d + 1) s`. -/
def mkNonMemCert {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) : NonMemCert n d where
  entries u := (findPathSteps G s d u).map (fun p => ⟨p⟩)

/-- **Completeness of Non-Membership Certification**: whenever `c_d = reachCount G d s` and
`v ∉ reachBall G (d + 1) s`, there exists a valid non-membership certificate. -/
theorem verifyNonMem_complete {n : ℕ} {G : Digraph n} {s v : Fin n} {d c_d : ℕ}
    (hc : c_d = reachCount G d s) (hnot : v ∉ reachBall G (d + 1) s) :
    ∃ cert : NonMemCert n d, verifyNonMem G s d c_d v cert = true := by
  refine ⟨mkNonMemCert G s d, ?_⟩
  have hnot' := not_mem_reachBall_succ.mp hnot
  have hloop : verifyNonMemLoop G s d v (mkNonMemCert G s d).entries (List.finRange n) 0 =
      some c_d := by
    rw [verifyNonMemLoop_eq_some_iff]
    constructor
    · intro u _ p hp
      simp only [mkNonMemCert, Option.map_eq_some_iff] at hp
      obtain ⟨steps, hsteps, rfl⟩ := hp
      have hvp : verifyPath G s u d ⟨steps⟩ = true :=
        (findPathSteps_spec G s d u).1 steps hsteps
      have hreach : u ∈ reachBall G d s :=
        mem_reachBall.mpr (verifyPathAux_sound G u steps s d hvp)
      exact ⟨hvp, (hnot' u hreach).1, (hnot' u hreach).2⟩
    · rw [Nat.zero_add, length_filter_finRange, hc, reachCount]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachBall]
      simp only [mkNonMemCert, Option.isSome_map]
      constructor
      · intro hr
        exact (findPathSteps_spec G s d u).2 hr
      · intro hsome
        obtain ⟨steps, hsteps⟩ := Option.isSome_iff_exists.mp hsome
        exact verifyPathAux_sound G u steps s d ((findPathSteps_spec G s d u).1 steps hsteps)
  simp [verifyNonMem, hloop]

/-- **Soundness and Completeness of Non-Membership Certification**. -/
theorem verifyNonMem_iff {n : ℕ} {G : Digraph n} {s v : Fin n} {d c_d : ℕ}
    (hc : c_d = reachCount G d s) :
    (∃ cert : NonMemCert n d, verifyNonMem G s d c_d v cert = true) ↔
      v ∉ reachBall G (d + 1) s :=
  ⟨fun ⟨_, h⟩ => verifyNonMem_sound hc h, verifyNonMem_complete hc⟩

/-! ### Part 3.3: Inductive Counting Step (`c_d → c_{d+1}`) -/

/-- For each vertex `v`, either a membership witness in `reachBall G (d + 1) s` or a non-membership
certificate against `reachBall G d s`. -/
inductive MemOrNonMemCert (n d : ℕ) : Type
  | mem (path : PathCert n (d + 1))
  | nonMem (cert : NonMemCert n d)

/-- Certificate for one inductive counting step `c_d → c_{d+1}`, classifying every vertex
`v = 0, 1, ..., n - 1` in order. -/
structure NextCountCert (n d : ℕ) : Type where
  /-- Membership or non-membership proof for each vertex `v`. -/
  entries : Fin n → MemOrNonMemCert n d

/-- Loop over `vs` verifying each membership/non-membership entry and counting certified members. -/
def verifyNextCountLoop {n : ℕ} (G : Digraph n) (s : Fin n) (d c_d : ℕ)
    (entries : Fin n → MemOrNonMemCert n d) : List (Fin n) → ℕ → Option ℕ
  | [], cnt => some cnt
  | v :: vs, cnt =>
    match entries v with
    | .mem p =>
      if verifyPath G s v (d + 1) p then
        verifyNextCountLoop G s d c_d entries vs (cnt + 1)
      else
        none
    | .nonMem nm =>
      if verifyNonMem G s d c_d v nm then
        verifyNextCountLoop G s d c_d entries vs cnt
      else
        none

/-- Verify an inductive counting step certificate `cert` claiming `c_next = reachCount G (d + 1) s`
given `c_d`. -/
def verifyNextCount {n : ℕ} (G : Digraph n) (s : Fin n) (d c_d c_next : ℕ)
    (cert : NextCountCert n d) : Bool :=
  match verifyNextCountLoop G s d c_d cert.entries (List.finRange n) 0 with
  | some cnt => cnt == c_next
  | none => false

private def MemOrNonMemCert.isMem {n d : ℕ} : MemOrNonMemCert n d → Bool
  | .mem _ => true
  | .nonMem _ => false

private lemma verifyNextCountLoop_eq_some_iff {n : ℕ} (G : Digraph n) (s : Fin n) (d c_d : ℕ)
    (entries : Fin n → MemOrNonMemCert n d) :
    ∀ (vs : List (Fin n)) (cnt final : ℕ),
      verifyNextCountLoop G s d c_d entries vs cnt = some final ↔
        (∀ v ∈ vs, match entries v with
          | .mem p => verifyPath G s v (d + 1) p = true
          | .nonMem nm => verifyNonMem G s d c_d v nm = true) ∧
        final = cnt + (vs.filter (fun v => (entries v).isMem)).length
  | [], cnt, final => by
    simp only [verifyNextCountLoop, Option.some.injEq, List.not_mem_nil, false_implies,
      implies_true, List.filter_nil, List.length_nil, Nat.add_zero, true_and]
    exact eq_comm
  | v :: vs, cnt, final => by
    simp only [verifyNextCountLoop, List.filter_cons]
    cases hv : entries v with
    | mem p =>
      have his : (MemOrNonMemCert.mem p).isMem = true := rfl
      rw [his]
      simp only [↓reduceIte, List.length_cons]
      by_cases hchk : verifyPath G s v (d + 1) p = true
      · rw [if_pos hchk, verifyNextCountLoop_eq_some_iff G s d c_d entries vs (cnt + 1) final]
        constructor
        · rintro ⟨hall, hfin⟩
          refine ⟨?_, by omega⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hv]; exact hchk
          · exact hall x hx'
        · rintro ⟨hall, hfin⟩
          exact ⟨fun x hx => hall x (List.mem_cons_of_mem v hx), by omega⟩
      · rw [if_neg hchk]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hall _
        have h := hall v (List.mem_cons_self ..)
        rw [hv] at h
        exact hchk h
    | nonMem nm =>
      have his : (MemOrNonMemCert.nonMem nm).isMem = false := rfl
      rw [his]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hchk : verifyNonMem G s d c_d v nm = true
      · rw [if_pos hchk, verifyNextCountLoop_eq_some_iff G s d c_d entries vs cnt final]
        constructor
        · rintro ⟨hall, hfin⟩
          refine ⟨?_, hfin⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · rw [hv]; exact hchk
          · exact hall x hx'
        · rintro ⟨hall, hfin⟩
          exact ⟨fun x hx => hall x (List.mem_cons_of_mem v hx), hfin⟩
      · rw [if_neg hchk]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hall _
        have h := hall v (List.mem_cons_self ..)
        rw [hv] at h
        exact hchk h

/-- Constructive inductive counting step certificate builder. -/
def mkNextCountCert {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) : NextCountCert n d where
  entries v :=
    match findPathSteps G s (d + 1) v with
    | some p => .mem ⟨p⟩
    | none => .nonMem (mkNonMemCert G s d)

/-- **Soundness and Completeness of Inductive Counting**: whenever `c_d = reachCount G d s`,
there exists a valid step certificate outputting `c_next` iff `c_next = reachCount G (d + 1) s`. -/
theorem verifyNextCount_iff {n : ℕ} {G : Digraph n} {s : Fin n} {d c_d c_next : ℕ}
    (hc : c_d = reachCount G d s) :
    (∃ cert : NextCountCert n d, verifyNextCount G s d c_d c_next cert = true) ↔
      c_next = reachCount G (d + 1) s := by
  constructor
  · rintro ⟨cert, hver⟩
    unfold verifyNextCount at hver
    cases hloop : verifyNextCountLoop G s d c_d cert.entries (List.finRange n) 0 with
    | none => simp [hloop] at hver
    | some cnt =>
      rw [hloop] at hver
      have hcnt : cnt = c_next := beq_iff_eq.mp hver
      obtain ⟨hall, hfin⟩ :=
        (verifyNextCountLoop_eq_some_iff G s d c_d cert.entries (List.finRange n) 0 cnt).mp hloop
      rw [← hcnt, hfin, Nat.zero_add, length_filter_finRange, reachCount]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hv := hall v (List.mem_finRange v)
      cases hve : cert.entries v with
      | mem p =>
        rw [hve] at hv
        simp only [MemOrNonMemCert.isMem, true_iff]
        exact mem_reachBall.mpr (verifyPathAux_sound G v p.steps s (d + 1) hv)
      | nonMem nm =>
        rw [hve] at hv
        simp only [MemOrNonMemCert.isMem, Bool.false_eq_true, false_iff]
        exact verifyNonMem_sound hc hv
  · intro hnext
    refine ⟨mkNextCountCert G s d, ?_⟩
    have hloop : verifyNextCountLoop G s d c_d (mkNextCountCert G s d).entries (List.finRange n) 0 =
        some c_next := by
      rw [verifyNextCountLoop_eq_some_iff]
      constructor
      · intro v _
        simp only [mkNextCountCert]
        cases hp : findPathSteps G s (d + 1) v with
        | some steps =>
          exact (findPathSteps_spec G s (d + 1) v).1 steps hp
        | none =>
          have hnot : v ∉ reachBall G (d + 1) s := by
            intro hmem
            have hsome := (findPathSteps_spec G s (d + 1) v).2 (mem_reachBall.mp hmem)
            simp [hp] at hsome
          have hnot' := not_mem_reachBall_succ.mp hnot
          have hnm : verifyNonMemLoop G s d v (mkNonMemCert G s d).entries (List.finRange n) 0 =
              some c_d := by
            rw [verifyNonMemLoop_eq_some_iff]
            constructor
            · intro u _ p hpu
              simp only [mkNonMemCert, Option.map_eq_some_iff] at hpu
              obtain ⟨st, hst, rfl⟩ := hpu
              have hvp := (findPathSteps_spec G s d u).1 st hst
              have hreach : u ∈ reachBall G d s :=
                mem_reachBall.mpr (verifyPathAux_sound G u st s d hvp)
              exact ⟨hvp, (hnot' u hreach).1, (hnot' u hreach).2⟩
            · rw [Nat.zero_add, length_filter_finRange, hc, reachCount]
              congr 1
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachBall]
              simp only [mkNonMemCert, Option.isSome_map]
              constructor
              · intro hr
                exact (findPathSteps_spec G s d u).2 hr
              · intro hs
                obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hs
                exact verifyPathAux_sound G u st s d ((findPathSteps_spec G s d u).1 st hst)
          simp [verifyNonMem, hnm]
      · rw [Nat.zero_add, length_filter_finRange, hnext, reachCount]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachBall]
        simp only [mkNextCountCert]
        cases hp : findPathSteps G s (d + 1) v with
        | some steps =>
          simp only [MemOrNonMemCert.isMem, iff_true]
          exact verifyPathAux_sound G v steps s (d + 1)
            ((findPathSteps_spec G s (d + 1) v).1 steps hp)
        | none =>
          simp only [MemOrNonMemCert.isMem, Bool.false_eq_true, iff_false]
          intro hr
          have hs := (findPathSteps_spec G s (d + 1) v).2 hr
          simp [hp] at hs
    simp [verifyNextCount, hloop]

/-! ### Part 3.4: Full Unreachability Certificate (`NL = coNL`) -/

/-- Full Immerman–Szelepcsényi unreachability certificate chaining `c_0 = 1 → c_1 → ... → c_{n-1}`
and finishing with a non-membership proof for `t` at radius `n - 1`. -/
structure UnreachCert (n : ℕ) : Type where
  /-- Claimed reachability counts `c_1, ..., c_{n-1}`. -/
  counts : Fin (n - 1) → ℕ
  /-- Inductive counting step certificates for `d = 0, ..., n - 2`. -/
  steps : (d : Fin (n - 1)) → NextCountCert n d.val
  /-- Final non-membership certificate for `t ∉ reachBall G n s` from `c_{n-1}`. -/
  finalNonMem : NonMemCert n (n - 1)

/-- Verify the prefix `c_0 = 1 → c_1 → ... → c_k` of an unreachability certificate. -/
def verifyCountChain {n : ℕ} (G : Digraph n) (s : Fin n) (counts : Fin (n - 1) → ℕ)
    (steps : (d : Fin (n - 1)) → NextCountCert n d.val) :
    (k : ℕ) → k ≤ n - 1 → Option ℕ
  | 0, _ => some 1
  | k + 1, hk =>
    match verifyCountChain G s counts steps k (Nat.le_of_succ_le hk) with
    | none => none
    | some c_k =>
      let c_next := counts ⟨k, hk⟩
      if verifyNextCount G s k c_k c_next (steps ⟨k, hk⟩) then
        some c_next
      else
        none

/-- Verify a full Immerman–Szelepcsényi unreachability certificate for `¬ Reachable G s t`. -/
def verifyUnreach {n : ℕ} (G : Digraph n) (s t : Fin n) (cert : UnreachCert n) : Bool :=
  match verifyCountChain G s cert.counts cert.steps (n - 1) le_rfl with
  | none => false
  | some c_last => (s != t) && verifyNonMem G s (n - 1) c_last t cert.finalNonMem

lemma verifyCountChain_sound {n : ℕ} (G : Digraph n) (s : Fin n)
    (counts : Fin (n - 1) → ℕ) (steps : (d : Fin (n - 1)) → NextCountCert n d.val) :
    ∀ (k : ℕ) (hk : k ≤ n - 1) (c : ℕ),
      verifyCountChain G s counts steps k hk = some c → c = reachCount G k s
  | 0, _, c, h => by
    simp only [verifyCountChain, Option.some.injEq] at h
    rw [← h, reachCount_zero]
  | k + 1, hk, c, h => by
    simp only [verifyCountChain] at h
    cases hprev : verifyCountChain G s counts steps k (Nat.le_of_succ_le hk) with
    | none => simp [hprev] at h
    | some c_k =>
      rw [hprev] at h
      dsimp only at h
      have hck : c_k = reachCount G k s :=
        verifyCountChain_sound G s counts steps k (Nat.le_of_succ_le hk) c_k hprev
      split at h
      · rename_i hstep
        injection h with hc
        subst hc
        exact (verifyNextCount_iff hck).mp ⟨steps ⟨k, hk⟩, hstep⟩
      · simp at h

/-- Constructive full unreachability certificate builder. -/
def mkUnreachCert {n : ℕ} (G : Digraph n) (s : Fin n) : UnreachCert n where
  counts d := reachCount G (d.val + 1) s
  steps d := mkNextCountCert G s d.val
  finalNonMem := mkNonMemCert G s (n - 1)

private lemma verifyNonMem_mkNonMemCert {n : ℕ} {G : Digraph n} {s v : Fin n} {d c_d : ℕ}
    (hc : c_d = reachCount G d s) (hnot : v ∉ reachBall G (d + 1) s) :
    verifyNonMem G s d c_d v (mkNonMemCert G s d) = true := by
  have hnot' := not_mem_reachBall_succ.mp hnot
  have hloop : verifyNonMemLoop G s d v (mkNonMemCert G s d).entries (List.finRange n) 0 =
      some c_d := by
    rw [verifyNonMemLoop_eq_some_iff]
    constructor
    · intro u _ p hp
      simp only [mkNonMemCert, Option.map_eq_some_iff] at hp
      obtain ⟨steps, hsteps, rfl⟩ := hp
      have hvp := (findPathSteps_spec G s d u).1 steps hsteps
      have hreach : u ∈ reachBall G d s :=
        mem_reachBall.mpr (verifyPathAux_sound G u steps s d hvp)
      exact ⟨hvp, (hnot' u hreach).1, (hnot' u hreach).2⟩
    · rw [Nat.zero_add, length_filter_finRange, hc, reachCount]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachBall]
      simp only [mkNonMemCert, Option.isSome_map]
      constructor
      · intro hr
        exact (findPathSteps_spec G s d u).2 hr
      · intro hs
        obtain ⟨steps, hsteps⟩ := Option.isSome_iff_exists.mp hs
        exact verifyPathAux_sound G u steps s d ((findPathSteps_spec G s d u).1 steps hsteps)
  simp [verifyNonMem, hloop]

private lemma verifyNextCount_mkNextCountCert {n : ℕ} {G : Digraph n} {s : Fin n} {d : ℕ} :
    verifyNextCount G s d (reachCount G d s) (reachCount G (d + 1) s)
      (mkNextCountCert G s d) = true := by
  have hloop : verifyNextCountLoop G s d (reachCount G d s) (mkNextCountCert G s d).entries
      (List.finRange n) 0 = some (reachCount G (d + 1) s) := by
    rw [verifyNextCountLoop_eq_some_iff]
    constructor
    · intro v _
      simp only [mkNextCountCert]
      cases hp : findPathSteps G s (d + 1) v with
      | some steps =>
        exact (findPathSteps_spec G s (d + 1) v).1 steps hp
      | none =>
        have hnot : v ∉ reachBall G (d + 1) s := by
          intro hmem
          have hsome := (findPathSteps_spec G s (d + 1) v).2 (mem_reachBall.mp hmem)
          simp [hp] at hsome
        exact verifyNonMem_mkNonMemCert rfl hnot
    · rw [Nat.zero_add, length_filter_finRange, reachCount]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_reachBall]
      simp only [mkNextCountCert]
      cases hp : findPathSteps G s (d + 1) v with
      | some steps =>
        simp only [MemOrNonMemCert.isMem, iff_true]
        exact verifyPathAux_sound G v steps s (d + 1)
          ((findPathSteps_spec G s (d + 1) v).1 steps hp)
      | none =>
        simp only [MemOrNonMemCert.isMem, Bool.false_eq_true, iff_false]
        intro hr
        have hs := (findPathSteps_spec G s (d + 1) v).2 hr
        simp [hp] at hs
  simp [verifyNextCount, hloop]

private lemma verifyCountChain_mkUnreachCert {n : ℕ} (G : Digraph n) (s : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n - 1),
      verifyCountChain G s (mkUnreachCert G s).counts (mkUnreachCert G s).steps k hk =
        some (reachCount G k s)
  | 0, _ => by simp [verifyCountChain, reachCount_zero]
  | k + 1, hk => by
    rw [verifyCountChain, verifyCountChain_mkUnreachCert G s k (Nat.le_of_succ_le hk)]
    simp only [mkUnreachCert, verifyNextCount_mkNextCountCert, ↓reduceIte]

/-- **Immerman–Szelepcsényi Theorem (`NL = coNL`, Certificate Form)**:
`t` is unreachable from `s` in `G` iff there exists a valid inductive-counting unreachability
certificate. -/
theorem immerman_szelepcsenyi_unreach_iff {n : ℕ} (G : Digraph n) (s t : Fin n) :
    ¬ Reachable G s t ↔ ∃ cert : UnreachCert n, verifyUnreach G s t cert = true := by
  constructor
  · intro hunreach
    refine ⟨mkUnreachCert G s, ?_⟩
    have hne : s ≠ t := by
      rintro rfl
      exact hunreach ⟨0, rfl⟩
    have hnot : t ∉ reachBall G (n - 1 + 1) s := by
      intro hmem
      exact hunreach ⟨n - 1 + 1, mem_reachBall.mp hmem⟩
    unfold verifyUnreach
    rw [verifyCountChain_mkUnreachCert G s (n - 1) le_rfl]
    simp [hne, mkUnreachCert, verifyNonMem_mkNonMemCert rfl hnot]
  · rintro ⟨cert, hver⟩ hreach
    unfold verifyUnreach at hver
    cases hchain : verifyCountChain G s cert.counts cert.steps (n - 1) le_rfl with
    | none => simp [hchain] at hver
    | some c_last =>
      rw [hchain] at hver
      simp only [Bool.and_eq_true] at hver
      have hclast : c_last = reachCount G (n - 1) s :=
        verifyCountChain_sound G s cert.counts cert.steps (n - 1) le_rfl c_last hchain
      have hnot : t ∉ reachBall G (n - 1 + 1) s :=
        verifyNonMem_sound hclast hver.2
      have hin : ReachableIn G (n - 1 + 1) s t :=
        (reachable_iff_reachableIn_of_ge G s t (Nat.le_succ (n - 1))).mp hreach
      exact hnot (mem_reachBall.mpr hin)

/-! ### Part 3.5: One-Way Read-Once `O(log n)`-Space Streaming Verifier -/

/-- One-way read-once token alphabet supplied by the nondeterministic prover to the `O(log n)`-space
Immerman–Szelepcsényi streaming verifier. -/
inductive ISToken (n : ℕ) : Type
  | startMem
  | startNonMem
  | skipU
  | witnessU
  | pathStep (nxt : Fin n)
  | pathEnd
  deriving DecidableEq, Repr

/-- Finite state space of the one-way read-once Immerman–Szelepcsényi streaming verifier.
Every state stores at most a constant number of vertex indices and counters bounded by `n`,
yielding polynomial cardinality and hence `O(log n)` bits of workspace. -/
inductive ISStreamState (n : ℕ) : Type
  | chooseV (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v : Fin n)
  | memPath (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v cur rem : Fin n)
  | nonMemScan (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v u : Fin n) (seen : Fin (n + 1))
  | nonMemPath (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v u : Fin n) (seen : Fin (n + 1))
      (cur rem : Fin n)
  | finalScan (c_last : Fin (n + 1)) (u : Fin n) (seen : Fin (n + 1))
  | finalPath (c_last : Fin (n + 1)) (u : Fin n) (seen : Fin (n + 1)) (cur rem : Fin n)
  | accept
  | reject
  deriving DecidableEq, Repr

/-- Product-sum representation of `ISStreamState n` for exact cardinality bounds. -/
abbrev ISStreamStateRepr (n : ℕ) : Type :=
  (Fin (n - 1) × Fin (n + 1) × Fin (n + 1) × Fin n) ⊕
  (Fin (n - 1) × Fin (n + 1) × Fin (n + 1) × Fin n × Fin n × Fin n) ⊕
  (Fin (n - 1) × Fin (n + 1) × Fin (n + 1) × Fin n × Fin n × Fin (n + 1)) ⊕
  (Fin (n - 1) × Fin (n + 1) × Fin (n + 1) × Fin n × Fin n × Fin (n + 1) × Fin n × Fin n) ⊕
  (Fin (n + 1) × Fin n × Fin (n + 1)) ⊕
  (Fin (n + 1) × Fin n × Fin (n + 1) × Fin n × Fin n) ⊕
  Unit ⊕ Unit

/-- Equivalence between `ISStreamState n` and `ISStreamStateRepr n`. -/
def isStreamStateEquiv (n : ℕ) : ISStreamState n ≃ ISStreamStateRepr n where
  toFun
    | .chooseV d c_d c_next v => Sum.inl (d, c_d, c_next, v)
    | .memPath d c_d c_next v cur rem => Sum.inr (Sum.inl (d, c_d, c_next, v, cur, rem))
    | .nonMemScan d c_d c_next v u seen =>
      Sum.inr (Sum.inr (Sum.inl (d, c_d, c_next, v, u, seen)))
    | .nonMemPath d c_d c_next v u seen cur rem =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, c_d, c_next, v, u, seen, cur, rem))))
    | .finalScan c_last u seen =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c_last, u, seen)))))
    | .finalPath c_last u seen cur rem =>
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c_last, u, seen, cur, rem))))))
    | .accept => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
    | .reject => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
  invFun
    | Sum.inl (d, c_d, c_next, v) => .chooseV d c_d c_next v
    | Sum.inr (Sum.inl (d, c_d, c_next, v, cur, rem)) => .memPath d c_d c_next v cur rem
    | Sum.inr (Sum.inr (Sum.inl (d, c_d, c_next, v, u, seen))) =>
      .nonMemScan d c_d c_next v u seen
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (d, c_d, c_next, v, u, seen, cur, rem)))) =>
      .nonMemPath d c_d c_next v u seen cur rem
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c_last, u, seen))))) =>
      .finalScan c_last u seen
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c_last, u, seen, cur, rem)))))) =>
      .finalPath c_last u seen cur rem
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))) => .accept
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))) => .reject
  left_inv st := by cases st <;> rfl
  right_inv x := by
    rcases x with x | x | x | x | x | x | u | u
    · rcases x with ⟨a, b, c, d⟩; rfl
    · rcases x with ⟨a, b, c, d, e, f⟩; rfl
    · rcases x with ⟨a, b, c, d, e, f⟩; rfl
    · rcases x with ⟨a, b, c, d, e, f, g, h⟩; rfl
    · rcases x with ⟨a, b, c⟩; rfl
    · rcases x with ⟨a, b, c, d, e⟩; rfl
    · cases u; rfl
    · cases u; rfl

instance instFintypeISStreamState (n : ℕ) : Fintype (ISStreamState n) :=
  Fintype.ofEquiv _ (isStreamStateEquiv n).symm

/-- **Polynomial State-Space Bound for Immerman–Szelepcsényi**: the streaming verifier has at most
`8 * (n + 1) ^ 8` states, hence requires only `O(log n)` bits of nondeterministic workspace. -/
theorem card_isStreamState_le_poly (n : ℕ) :
    Fintype.card (ISStreamState n) ≤ 8 * (n + 1) ^ 8 := by
  rw [Fintype.card_congr (isStreamStateEquiv n)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  set m := n + 1
  have hm1 : 1 ≤ m := Nat.succ_pos n
  have hn : n ≤ m := Nat.le_succ n
  have hnm : n - 1 ≤ m := by omega
  have hpow : ∀ a b, a ≤ b → m ^ a ≤ m ^ b := fun a b hab => Nat.pow_le_pow_right hm1 hab
  have t1 : (n - 1) * (m * (m * n)) ≤ m ^ 8 := by
    calc (n - 1) * (m * (m * n)) ≤ m * (m * (m * m)) := by gcongr
      _ = m ^ 4 := by ring
      _ ≤ m ^ 8 := hpow 4 8 (by decide)
  have t2 : (n - 1) * (m * (m * (n * (n * n)))) ≤ m ^ 8 := by
    calc (n - 1) * (m * (m * (n * (n * n)))) ≤ m * (m * (m * (m * (m * m)))) := by gcongr
      _ = m ^ 6 := by ring
      _ ≤ m ^ 8 := hpow 6 8 (by decide)
  have t3 : (n - 1) * (m * (m * (n * (n * m)))) ≤ m ^ 8 := by
    calc (n - 1) * (m * (m * (n * (n * m)))) ≤ m * (m * (m * (m * (m * m)))) := by gcongr
      _ = m ^ 6 := by ring
      _ ≤ m ^ 8 := hpow 6 8 (by decide)
  have t4 : (n - 1) * (m * (m * (n * (n * (m * (n * n)))))) ≤ m ^ 8 := by
    calc (n - 1) * (m * (m * (n * (n * (m * (n * n)))))) ≤
          m * (m * (m * (m * (m * (m * (m * m)))))) := by gcongr
      _ = m ^ 8 := by ring
  have t5 : m * (n * m) ≤ m ^ 8 := by
    calc m * (n * m) ≤ m * (m * m) := by gcongr
      _ = m ^ 3 := by ring
      _ ≤ m ^ 8 := hpow 3 8 (by decide)
  have t6 : m * (n * (m * (n * n))) ≤ m ^ 8 := by
    calc m * (n * (m * (n * n))) ≤ m * (m * (m * (m * m))) := by gcongr
      _ = m ^ 5 := by ring
      _ ≤ m ^ 8 := hpow 5 8 (by decide)
  have t7 : 1 ≤ m ^ 8 := Nat.one_le_pow 8 m hm1
  omega

/-- Logarithmic workspace corollary: the state of `ISStreamState n` fits in
`8 * Nat.clog 2 (n + 1) + 3` bits. -/
theorem clog_card_isStreamState_le (n : ℕ) :
    Nat.clog 2 (Fintype.card (ISStreamState n)) ≤ 8 * Nat.clog 2 (n + 1) + 3 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hlog : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  calc
    Fintype.card (ISStreamState n) ≤ 8 * (n + 1) ^ 8 := card_isStreamState_le_poly n
    _ ≤ 8 * (2 ^ Nat.clog 2 (n + 1)) ^ 8 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hlog 8)
    _ = 2 ^ (8 * Nat.clog 2 (n + 1) + 3) := by
      rw [← pow_mul, mul_comm (Nat.clog 2 (n + 1)) 8, pow_add]
      ring

/-- Helper advancing to the next outer vertex `v` (or next distance round `d`, or final scan). -/
def isAdvanceV {n : ℕ} (s : Fin n) (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v : Fin n) :
    ISStreamState n :=
  if hv : v.val + 1 < n then
    .chooseV d c_d c_next ⟨v.val + 1, hv⟩
  else if hd : d.val + 1 < n - 1 then
    .chooseV ⟨d.val + 1, hd⟩ c_next ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩
  else
    .finalScan c_next ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩

/-- Helper advancing `u` inside a non-membership scan during round `d`. -/
def isAdvanceNonMemU {n : ℕ} (s : Fin n) (d : Fin (n - 1)) (c_d c_next : Fin (n + 1))
    (v u : Fin n) (seen : Fin (n + 1)) : ISStreamState n :=
  if hu : u.val + 1 < n then
    .nonMemScan d c_d c_next v ⟨u.val + 1, hu⟩ seen
  else if seen == c_d then
    isAdvanceV s d c_d c_next v
  else
    .reject

/-- Helper advancing `u` inside the final non-membership scan for target `t`. -/
def isAdvanceFinalU {n : ℕ} (c_last : Fin (n + 1)) (u : Fin n) (seen : Fin (n + 1)) :
    ISStreamState n :=
  if hu : u.val + 1 < n then
    .finalScan c_last ⟨u.val + 1, hu⟩ seen
  else if seen == c_last then
    .accept
  else
    .reject

/-- Initial state of the one-way streaming verifier for `¬ Reachable G s t`. -/
def isStreamInit {n : ℕ} (s t : Fin n) : ISStreamState n :=
  if s == t then
    .reject
  else if h : 0 < n - 1 then
    .chooseV ⟨0, h⟩ ⟨1, by omega⟩ ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩
  else
    .reject

/-- Single-token transition of the one-way read-once Immerman–Szelepcsényi streaming verifier. -/
def isStreamStep {n : ℕ} (G : Digraph n) (s t : Fin n) (st : ISStreamState n) (tok : ISToken n) :
    ISStreamState n :=
  match st with
  | .chooseV d c_d c_next v =>
    match tok with
    | .startMem => .memPath d c_d c_next v s ⟨d.val + 1, by omega⟩
    | .startNonMem => .nonMemScan d c_d c_next v ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩
    | _ => .reject
  | .memPath d c_d c_next v cur rem =>
    match tok with
    | .pathStep nxt =>
      if hrem : 0 < rem.val then
        if G.adj cur nxt then
          .memPath d c_d c_next v nxt ⟨rem.val - 1, by omega⟩
        else
          .reject
      else
        .reject
    | .pathEnd =>
      if cur == v then
        if hc : c_next.val + 1 < n + 1 then
          isAdvanceV s d c_d ⟨c_next.val + 1, hc⟩ v
        else
          .reject
      else
        .reject
    | _ => .reject
  | .nonMemScan d c_d c_next v u seen =>
    match tok with
    | .skipU => isAdvanceNonMemU s d c_d c_next v u seen
    | .witnessU =>
      if (u != v) && !G.adj u v then
        .nonMemPath d c_d c_next v u seen s ⟨d.val, by omega⟩
      else
        .reject
    | _ => .reject
  | .nonMemPath d c_d c_next v u seen cur rem =>
    match tok with
    | .pathStep nxt =>
      if hrem : 0 < rem.val then
        if G.adj cur nxt then
          .nonMemPath d c_d c_next v u seen nxt ⟨rem.val - 1, by omega⟩
        else
          .reject
      else
        .reject
    | .pathEnd =>
      if cur == u then
        if hs : seen.val + 1 < n + 1 then
          isAdvanceNonMemU s d c_d c_next v u ⟨seen.val + 1, hs⟩
        else
          .reject
      else
        .reject
    | _ => .reject
  | .finalScan c_last u seen =>
    match tok with
    | .skipU => isAdvanceFinalU c_last u seen
    | .witnessU =>
      if (u != t) && !G.adj u t then
        .finalPath c_last u seen s ⟨n - 1, by have := s.pos; omega⟩
      else
        .reject
    | _ => .reject
  | .finalPath c_last u seen cur rem =>
    match tok with
    | .pathStep nxt =>
      if hrem : 0 < rem.val then
        if G.adj cur nxt then
          .finalPath c_last u seen nxt ⟨rem.val - 1, by omega⟩
        else
          .reject
      else
        .reject
    | .pathEnd =>
      if cur == u then
        if hs : seen.val + 1 < n + 1 then
          isAdvanceFinalU c_last u ⟨seen.val + 1, hs⟩
        else
          .reject
      else
        .reject
    | _ => .reject
  | .accept => .reject
  | .reject => .reject

/-- Run the streaming verifier on a token stream from a given starting state. -/
def isStreamRun {n : ℕ} (G : Digraph n) (s t : Fin n) (stream : List (ISToken n))
    (st : ISStreamState n) : ISStreamState n :=
  stream.foldl (isStreamStep G s t) st

/-- Top-level acceptance predicate of the one-way read-once `O(log n)`-space streaming verifier. -/
def isStreamAccepts {n : ℕ} (G : Digraph n) (s t : Fin n) (stream : List (ISToken n)) : Bool :=
  isStreamRun G s t stream (isStreamInit s t) == .accept

private def reachBefore {n : ℕ} (G : Digraph n) (s : Fin n) (d bound : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < bound ∧ x ∈ reachBall G d s)

private def goodBefore {n : ℕ} (G : Digraph n) (s v : Fin n) (d bound : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n =>
    x.val < bound ∧ x ∈ reachBall G d s ∧ x ≠ v ∧ G.adj x v = false)

private lemma reachBefore_zero {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) :
    reachBefore G s d 0 = ∅ := by
  ext x; simp [reachBefore]

private lemma reachBefore_full {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) :
    reachBefore G s d n = reachBall G d s := by
  ext x; simp [reachBefore]

private lemma reachBefore_succ_of_mem {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) (v : Fin n)
    (hv : v ∈ reachBall G d s) :
    (reachBefore G s d (v.val + 1)).card = (reachBefore G s d v.val).card + 1 := by
  have heq : reachBefore G s d (v.val + 1) = insert v (reachBefore G s d v.val) := by
    ext x
    simp only [reachBefore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hx⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | ⟨hlt, hx⟩)
      · exact ⟨Nat.lt_succ_self _, hv⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hx⟩
  have hnot : v ∉ reachBefore G s d v.val := by simp [reachBefore]
  rw [heq, Finset.card_insert_of_notMem hnot]

private lemma reachBefore_succ_of_notMem {n : ℕ} (G : Digraph n) (s : Fin n) (d : ℕ) (v : Fin n)
    (hv : v ∉ reachBall G d s) :
    reachBefore G s d (v.val + 1) = reachBefore G s d v.val := by
  ext x
  simp only [reachBefore, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hx⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
    · exact ⟨h, hx⟩
    · exact absurd (Fin.ext h ▸ hx) hv
  · rintro ⟨hlt, hx⟩
    exact ⟨Nat.lt_succ_of_lt hlt, hx⟩

private lemma goodBefore_mono {n : ℕ} (G : Digraph n) (s v : Fin n) (d : ℕ) {a b : ℕ}
    (hab : a ≤ b) : goodBefore G s v d a ⊆ goodBefore G s v d b := by
  intro x hx
  simp only [goodBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ⟨lt_of_lt_of_le hx.1 hab, hx.2⟩

private lemma goodBefore_succ_of_good {n : ℕ} (G : Digraph n) (s v u : Fin n) (d : ℕ)
    (hu : u ∈ reachBall G d s) (hne : u ≠ v) (hadj : G.adj u v = false) :
    (goodBefore G s v d (u.val + 1)).card = (goodBefore G s v d u.val).card + 1 := by
  have heq : goodBefore G s v d (u.val + 1) = insert u (goodBefore G s v d u.val) := by
    ext x
    simp only [goodBefore, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨hlt, hx, hne', hadj'⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
      · exact Or.inr ⟨h, hx, hne', hadj'⟩
      · exact Or.inl (Fin.ext h)
    · rintro (rfl | ⟨hlt, hx, hne', hadj'⟩)
      · exact ⟨Nat.lt_succ_self _, hu, hne, hadj⟩
      · exact ⟨Nat.lt_succ_of_lt hlt, hx, hne', hadj'⟩
  have hnot : u ∉ goodBefore G s v d u.val := by simp [goodBefore]
  rw [heq, Finset.card_insert_of_notMem hnot]

private lemma not_mem_reachBall_succ_of_goodBefore_card {n : ℕ} (G : Digraph n) (s v : Fin n)
    (d : ℕ) (hcard : reachCount G d s ≤ (goodBefore G s v d n).card) :
    v ∉ reachBall G (d + 1) s := by
  have hsub : goodBefore G s v d n ⊆ reachBall G d s := by
    intro x hx
    simp only [goodBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx.2.1
  have heq : goodBefore G s v d n = reachBall G d s :=
    Finset.eq_of_subset_of_card_le hsub hcard
  rw [not_mem_reachBall_succ]
  intro u hu
  rw [← heq] at hu
  simp only [goodBefore, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  exact hu.2.2

/-- Soundness invariant preserved by every step of `isStreamStep`. -/
private def ISStreamInv {n : ℕ} (G : Digraph n) (s t : Fin n) : ISStreamState n → Prop
  | .chooseV d c_d c_next v =>
    c_d.val = reachCount G d.val s ∧
    c_next.val = (reachBefore G s (d.val + 1) v.val).card
  | .memPath d c_d c_next v cur rem =>
    c_d.val = reachCount G d.val s ∧
    c_next.val = (reachBefore G s (d.val + 1) v.val).card ∧
    rem.val ≤ d.val + 1 ∧
    ReachableIn G ((d.val + 1) - rem.val) s cur
  | .nonMemScan d c_d c_next v u seen =>
    c_d.val = reachCount G d.val s ∧
    c_next.val = (reachBefore G s (d.val + 1) v.val).card ∧
    seen.val ≤ (goodBefore G s v d.val u.val).card
  | .nonMemPath d c_d c_next v u seen cur rem =>
    c_d.val = reachCount G d.val s ∧
    c_next.val = (reachBefore G s (d.val + 1) v.val).card ∧
    seen.val ≤ (goodBefore G s v d.val u.val).card ∧
    u ≠ v ∧ G.adj u v = false ∧
    rem.val ≤ d.val ∧
    ReachableIn G (d.val - rem.val) s cur
  | .finalScan c_last u seen =>
    c_last.val = reachCount G (n - 1) s ∧
    seen.val ≤ (goodBefore G s t (n - 1) u.val).card
  | .finalPath c_last u seen cur rem =>
    c_last.val = reachCount G (n - 1) s ∧
    seen.val ≤ (goodBefore G s t (n - 1) u.val).card ∧
    u ≠ t ∧ G.adj u t = false ∧
    rem.val ≤ n - 1 ∧
    ReachableIn G ((n - 1) - rem.val) s cur
  | .accept => ¬ Reachable G s t
  | .reject => True

private lemma isAdvanceV_inv {n : ℕ} (G : Digraph n) (s t : Fin n)
    (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v : Fin n)
    (hcd : c_d.val = reachCount G d.val s)
    (hcn : c_next.val = (reachBefore G s (d.val + 1) (v.val + 1)).card) :
    ISStreamInv G s t (isAdvanceV s d c_d c_next v) := by
  unfold isAdvanceV
  split_ifs with hv hd
  · exact ⟨hcd, hcn⟩
  · have hvn : v.val + 1 = n := by omega
    rw [hvn, reachBefore_full] at hcn
    exact ⟨hcn, by simp [reachBefore_zero]⟩
  · have hvn : v.val + 1 = n := by omega
    have hdn : d.val + 1 = n - 1 := by omega
    rw [hvn, reachBefore_full, hdn] at hcn
    exact ⟨hcn, by simp [goodBefore]⟩

private lemma isAdvanceNonMemU_inv {n : ℕ} (G : Digraph n) (s t : Fin n)
    (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v u : Fin n) (seen : Fin (n + 1))
    (hcd : c_d.val = reachCount G d.val s)
    (hcn : c_next.val = (reachBefore G s (d.val + 1) v.val).card)
    (hseen : seen.val ≤ (goodBefore G s v d.val (u.val + 1)).card) :
    ISStreamInv G s t (isAdvanceNonMemU s d c_d c_next v u seen) := by
  unfold isAdvanceNonMemU
  split_ifs with hu heq
  · exact ⟨hcd, hcn, hseen⟩
  · have hun : u.val + 1 = n := by omega
    have hsc : seen.val = c_d.val := congrArg Fin.val (beq_iff_eq.mp heq)
    rw [hun] at hseen
    have hnot : v ∉ reachBall G (d.val + 1) s :=
      not_mem_reachBall_succ_of_goodBefore_card G s v d.val (by omega)
    rw [← reachBefore_succ_of_notMem G s (d.val + 1) v hnot] at hcn
    exact isAdvanceV_inv G s t d c_d c_next v hcd hcn
  · trivial

private lemma isAdvanceFinalU_inv {n : ℕ} (G : Digraph n) (s t : Fin n)
    (c_last : Fin (n + 1)) (u : Fin n) (seen : Fin (n + 1))
    (hcl : c_last.val = reachCount G (n - 1) s)
    (hseen : seen.val ≤ (goodBefore G s t (n - 1) (u.val + 1)).card) :
    ISStreamInv G s t (isAdvanceFinalU c_last u seen) := by
  unfold isAdvanceFinalU
  split_ifs with hu heq
  · exact ⟨hcl, hseen⟩
  · have hun : u.val + 1 = n := by omega
    have hsc : seen.val = c_last.val := congrArg Fin.val (beq_iff_eq.mp heq)
    rw [hun] at hseen
    have hnot : t ∉ reachBall G (n - 1 + 1) s :=
      not_mem_reachBall_succ_of_goodBefore_card G s t (n - 1) (by omega)
    intro hreach
    exact hnot (mem_reachBall.mpr ((reachable_iff_reachableIn_of_ge G s t (Nat.le_succ _)).mp hreach))
  · trivial

private lemma isStreamInv_init {n : ℕ} (G : Digraph n) (s t : Fin n) :
    ISStreamInv G s t (isStreamInit s t) := by
  unfold isStreamInit
  split_ifs with hst h0
  · trivial
  · exact ⟨by simp [reachCount_zero], by simp [reachBefore_zero]⟩
  · trivial

private lemma isStreamInv_step {n : ℕ} (G : Digraph n) (s t : Fin n)
    (st : ISStreamState n) (tok : ISToken n) (hinv : ISStreamInv G s t st) :
    ISStreamInv G s t (isStreamStep G s t st tok) := by
  cases st with
  | chooseV d c_d c_next v =>
    cases tok with
    | startMem =>
      simp only [isStreamStep]
      exact ⟨hinv.1, hinv.2, le_rfl, by simp [reachableIn_refl]⟩
    | startNonMem =>
      simp only [isStreamStep]
      exact ⟨hinv.1, hinv.2, by simp [goodBefore]⟩
    | _ => simp [isStreamStep, ISStreamInv]
  | memPath d c_d c_next v cur rem =>
    cases tok with
    | pathStep nxt =>
      simp only [isStreamStep]
      split_ifs with hrem hadj
      · have hle := hinv.2.2.1
        refine ⟨hinv.1, hinv.2.1, by dsimp; omega, ?_⟩
        have heq : d.val + 1 - (rem.val - 1) = (d.val + 1 - rem.val) + 1 := by omega
        rw [heq]
        exact Or.inr ⟨cur, hinv.2.2.2, hadj⟩
      · trivial
      · trivial
    | pathEnd =>
      simp only [isStreamStep]
      split_ifs with hcur hc
      · have hv : v ∈ reachBall G (d.val + 1) s := by
          have heq : cur = v := beq_iff_eq.mp hcur
          subst heq
          exact mem_reachBall.mpr (reachableIn_mono (Nat.sub_le _ _) hinv.2.2.2)
        have hcn' : c_next.val + 1 = (reachBefore G s (d.val + 1) (v.val + 1)).card := by
          rw [reachBefore_succ_of_mem G s (d.val + 1) v hv, hinv.2.1]
        exact isAdvanceV_inv G s t d c_d ⟨c_next.val + 1, hc⟩ v hinv.1 hcn'
      · trivial
      · trivial
    | _ => simp [isStreamStep, ISStreamInv]
  | nonMemScan d c_d c_next v u seen =>
    cases tok with
    | skipU =>
      simp only [isStreamStep]
      have hle : seen.val ≤ (goodBefore G s v d.val (u.val + 1)).card :=
        le_trans hinv.2.2 (Finset.card_le_card (goodBefore_mono G s v d.val (Nat.le_succ u.val)))
      exact isAdvanceNonMemU_inv G s t d c_d c_next v u seen hinv.1 hinv.2.1 hle
    | witnessU =>
      simp only [isStreamStep]
      split_ifs with hchk
      · simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hchk
        exact ⟨hinv.1, hinv.2.1, hinv.2.2, hchk.1, hchk.2, le_rfl, by simp [reachableIn_refl]⟩
      · trivial
    | _ => simp [isStreamStep, ISStreamInv]
  | nonMemPath d c_d c_next v u seen cur rem =>
    cases tok with
    | pathStep nxt =>
      simp only [isStreamStep]
      split_ifs with hrem hadj
      · have hle := hinv.2.2.2.2.2.1
        refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1, by dsimp; omega, ?_⟩
        have heq : d.val - (rem.val - 1) = (d.val - rem.val) + 1 := by omega
        rw [heq]
        exact Or.inr ⟨cur, hinv.2.2.2.2.2.2, hadj⟩
      · trivial
      · trivial
    | pathEnd =>
      simp only [isStreamStep]
      split_ifs with hcur hs
      · have hu : u ∈ reachBall G d.val s := by
          have heq : cur = u := beq_iff_eq.mp hcur
          subst heq
          exact mem_reachBall.mpr (reachableIn_mono (Nat.sub_le _ _) hinv.2.2.2.2.2.2)
        have hle : seen.val + 1 ≤ (goodBefore G s v d.val (u.val + 1)).card := by
          rw [goodBefore_succ_of_good G s v u d.val hu hinv.2.2.2.1 hinv.2.2.2.2.1]
          exact Nat.add_le_add_right hinv.2.2.1 1
        exact isAdvanceNonMemU_inv G s t d c_d c_next v u ⟨seen.val + 1, hs⟩ hinv.1 hinv.2.1 hle
      · trivial
      · trivial
    | _ => simp [isStreamStep, ISStreamInv]
  | finalScan c_last u seen =>
    cases tok with
    | skipU =>
      simp only [isStreamStep]
      have hle : seen.val ≤ (goodBefore G s t (n - 1) (u.val + 1)).card :=
        le_trans hinv.2 (Finset.card_le_card (goodBefore_mono G s t (n - 1) (Nat.le_succ u.val)))
      exact isAdvanceFinalU_inv G s t c_last u seen hinv.1 hle
    | witnessU =>
      simp only [isStreamStep]
      split_ifs with hchk
      · simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hchk
        exact ⟨hinv.1, hinv.2, hchk.1, hchk.2, le_rfl, by simp [reachableIn_refl]⟩
      · trivial
    | _ => simp [isStreamStep, ISStreamInv]
  | finalPath c_last u seen cur rem =>
    cases tok with
    | pathStep nxt =>
      simp only [isStreamStep]
      split_ifs with hrem hadj
      · refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, by omega, ?_⟩
        have heq : n - 1 - (rem.val - 1) = (n - 1 - rem.val) + 1 := by omega
        rw [heq]
        exact Or.inr ⟨cur, hinv.2.2.2.2.2, hadj⟩
      · trivial
      · trivial
    | pathEnd =>
      simp only [isStreamStep]
      split_ifs with hcur hs
      · have hu : u ∈ reachBall G (n - 1) s := by
          have heq : cur = u := beq_iff_eq.mp hcur
          subst heq
          exact mem_reachBall.mpr (reachableIn_mono (Nat.sub_le _ _) hinv.2.2.2.2.2)
        have hle : seen.val + 1 ≤ (goodBefore G s t (n - 1) (u.val + 1)).card := by
          rw [goodBefore_succ_of_good G s t u (n - 1) hu hinv.2.2.1 hinv.2.2.2.1]
          exact Nat.add_le_add_right hinv.2.1 1
        exact isAdvanceFinalU_inv G s t c_last u ⟨seen.val + 1, hs⟩ hinv.1 hle
      · trivial
      · trivial
    | _ => simp [isStreamStep, ISStreamInv]
  | accept => simp [isStreamStep, ISStreamInv]
  | reject => simp [isStreamStep, ISStreamInv]

private lemma isStreamRun_inv {n : ℕ} (G : Digraph n) (s t : Fin n) :
    ∀ (stream : List (ISToken n)) (st : ISStreamState n),
      ISStreamInv G s t st → ISStreamInv G s t (isStreamRun G s t stream st)
  | [], _, hinv => hinv
  | tok :: rest, st, hinv =>
    isStreamRun_inv G s t rest (isStreamStep G s t st tok) (isStreamInv_step G s t st tok hinv)

/-- **Soundness of the One-Way Streaming Verifier**: if any token stream is accepted, then `t` is
unreachable from `s`. -/
theorem isStreamAccepts_sound {n : ℕ} {G : Digraph n} {s t : Fin n}
    {stream : List (ISToken n)} (hacc : isStreamAccepts G s t stream = true) :
    ¬ Reachable G s t := by
  have heq : isStreamRun G s t stream (isStreamInit s t) = .accept := beq_iff_eq.mp hacc
  have hinv := isStreamRun_inv G s t stream (isStreamInit s t) (isStreamInv_init G s t)
  rw [heq] at hinv
  exact hinv

/-! ### Encoding an `UnreachCert` into a One-Way Token Stream -/

/-- Encode a path witness as `pathStep` tokens followed by `pathEnd`. -/
def encodePath {n d : ℕ} (p : PathCert n d) : List (ISToken n) :=
  p.steps.map ISToken.pathStep ++ [.pathEnd]

/-- Encode a single vertex `u` entry of a `NonMemCert`. -/
def encodeNonMemEntry {n d : ℕ} (entry : Option (PathCert n d)) : List (ISToken n) :=
  match entry with
  | none => [.skipU]
  | some p => .witnessU :: encodePath p

/-- Encode a `NonMemCert` as a one-way token stream scanning `u = 0, ..., n - 1`. -/
def encodeNonMem {n d : ℕ} (nm : NonMemCert n d) : List (ISToken n) :=
  (List.finRange n).flatMap (fun u => encodeNonMemEntry (nm.entries u))

/-- Encode a single vertex `v` entry of a `NextCountCert`. -/
def encodeNextCountEntry {n d : ℕ} (entry : MemOrNonMemCert n d) : List (ISToken n) :=
  match entry with
  | .mem p => .startMem :: encodePath p
  | .nonMem nm => .startNonMem :: encodeNonMem nm

/-- Encode a `NextCountCert` as a one-way token stream scanning `v = 0, ..., n - 1`. -/
def encodeNextCount {n d : ℕ} (nc : NextCountCert n d) : List (ISToken n) :=
  (List.finRange n).flatMap (fun v => encodeNextCountEntry (nc.entries v))

/-- Encode a full `UnreachCert` as a one-way read-once token stream. -/
def encodeUnreach {n : ℕ} (cert : UnreachCert n) : List (ISToken n) :=
  (List.finRange (n - 1)).flatMap (fun d => encodeNextCount (cert.steps d)) ++
    encodeNonMem cert.finalNonMem

private lemma isStreamRun_append {n : ℕ} (G : Digraph n) (s t : Fin n)
    (a b : List (ISToken n)) (st : ISStreamState n) :
    isStreamRun G s t (a ++ b) st = isStreamRun G s t b (isStreamRun G s t a st) :=
  List.foldl_append

private lemma isStreamRun_encodePath_mem {n : ℕ} (G : Digraph n) (s t : Fin n)
    (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v : Fin n)
    (hc : c_next.val + 1 < n + 1) :
    ∀ (steps : List (Fin n)) (cur rem : Fin n),
      verifyPathAux G v cur rem.val steps = true →
      isStreamRun G s t (steps.map ISToken.pathStep ++ [.pathEnd])
        (.memPath d c_d c_next v cur rem) =
        isAdvanceV s d c_d ⟨c_next.val + 1, hc⟩ v
  | [], cur, rem, h => by
    simp only [verifyPathAux, beq_iff_eq] at h
    subst h
    simp [isStreamRun, isStreamStep, hc]
  | nxt :: rest, cur, rem, h => by
    cases hrem : rem.val with
    | zero =>
      rw [hrem] at h
      simp [verifyPathAux] at h
    | succ r =>
      rw [hrem] at h
      simp only [verifyPathAux, Bool.and_eq_true] at h
      have hpos : 0 < rem.val := by omega
      have hsub : rem.val - 1 = r := by omega
      simp only [List.map_cons, List.cons_append, isStreamRun, List.foldl_cons, isStreamStep,
        hpos, ↓reduceDIte, h.1, ↓reduceIte]
      exact isStreamRun_encodePath_mem G s t d c_d c_next v hc rest nxt
        ⟨rem.val - 1, by omega⟩ (hsub.symm ▸ h.2)

private lemma isStreamRun_encodePath_nonMem {n : ℕ} (G : Digraph n) (s t : Fin n)
    (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v u : Fin n) (seen : Fin (n + 1))
    (hs : seen.val + 1 < n + 1) :
    ∀ (steps : List (Fin n)) (cur rem : Fin n),
      verifyPathAux G u cur rem.val steps = true →
      isStreamRun G s t (steps.map ISToken.pathStep ++ [.pathEnd])
        (.nonMemPath d c_d c_next v u seen cur rem) =
        isAdvanceNonMemU s d c_d c_next v u ⟨seen.val + 1, hs⟩
  | [], cur, rem, h => by
    simp only [verifyPathAux, beq_iff_eq] at h
    subst h
    simp [isStreamRun, isStreamStep, hs]
  | nxt :: rest, cur, rem, h => by
    cases hrem : rem.val with
    | zero =>
      rw [hrem] at h
      simp [verifyPathAux] at h
    | succ r =>
      rw [hrem] at h
      simp only [verifyPathAux, Bool.and_eq_true] at h
      have hpos : 0 < rem.val := by omega
      have hsub : rem.val - 1 = r := by omega
      simp only [List.map_cons, List.cons_append, isStreamRun, List.foldl_cons, isStreamStep,
        hpos, ↓reduceDIte, h.1, ↓reduceIte]
      exact isStreamRun_encodePath_nonMem G s t d c_d c_next v u seen hs rest nxt
        ⟨rem.val - 1, by omega⟩ (hsub.symm ▸ h.2)

private lemma isStreamRun_encodePath_final {n : ℕ} (G : Digraph n) (s t : Fin n)
    (c_last : Fin (n + 1)) (u : Fin n) (seen : Fin (n + 1))
    (hs : seen.val + 1 < n + 1) :
    ∀ (steps : List (Fin n)) (cur rem : Fin n),
      verifyPathAux G u cur rem.val steps = true →
      isStreamRun G s t (steps.map ISToken.pathStep ++ [.pathEnd])
        (.finalPath c_last u seen cur rem) =
        isAdvanceFinalU c_last u ⟨seen.val + 1, hs⟩
  | [], cur, rem, h => by
    simp only [verifyPathAux, beq_iff_eq] at h
    subst h
    simp [isStreamRun, isStreamStep, hs]
  | nxt :: rest, cur, rem, h => by
    cases hrem : rem.val with
    | zero =>
      rw [hrem] at h
      simp [verifyPathAux] at h
    | succ r =>
      rw [hrem] at h
      simp only [verifyPathAux, Bool.and_eq_true] at h
      have hpos : 0 < rem.val := by omega
      have hsub : rem.val - 1 = r := by omega
      simp only [List.map_cons, List.cons_append, isStreamRun, List.foldl_cons, isStreamStep,
        hpos, ↓reduceDIte, h.1, ↓reduceIte]
      exact isStreamRun_encodePath_final G s t c_last u seen hs rest nxt
        ⟨rem.val - 1, by omega⟩ (hsub.symm ▸ h.2)

private lemma finRange_drop_cons {n : ℕ} (u : Fin n) :
    (List.finRange n).drop u.val =
      u :: if u.val + 1 < n then (List.finRange n).drop (u.val + 1) else [] := by
  have hlen : u.val < (List.finRange n).length := by simp [u.isLt]
  rw [List.drop_eq_getElem_cons hlen]
  simp only [List.getElem_finRange]
  congr 1
  split_ifs with h
  · rfl
  · rw [List.drop_eq_nil_of_le (by simp; omega)]

private lemma isStreamRun_encodeNonMem_loop {n : ℕ} (G : Digraph n) (s t : Fin n)
    (d : Fin (n - 1)) (c_d c_next : Fin (n + 1)) (v : Fin n)
    (nm : NonMemCert n d.val) :
    ∀ (rem : ℕ) (u : Fin n) (seen : Fin (n + 1)),
      n - 1 - u.val = rem →
      seen.val ≤ u.val →
      verifyNonMemLoop G s d.val v nm.entries ((List.finRange n).drop u.val) seen.val =
        some c_d.val →
      isStreamRun G s t
        (((List.finRange n).drop u.val).flatMap (fun x => encodeNonMemEntry (nm.entries x)))
        (.nonMemScan d c_d c_next v u seen) =
        isAdvanceV s d c_d c_next v
  | 0, u, seen, hrem, hsu, hloop => by
    have hlast : ¬ u.val + 1 < n := by omega
    rw [finRange_drop_cons u, if_neg hlast] at hloop ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [verifyNonMemLoop] at hloop
    cases hu : nm.entries u with
    | none =>
      rw [hu] at hloop
      have hsc : seen = c_d := Fin.ext (Option.some.inj hloop)
      simp [encodeNonMemEntry, isStreamRun, isStreamStep, isAdvanceNonMemU, hlast, hsc]
    | some p =>
      rw [hu] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hchk
        have hsc : seen.val + 1 = c_d.val := Option.some.inj hloop
        have hslt : seen.val + 1 < n + 1 := by omega
        simp only [Bool.and_eq_true] at hchk
        simp only [encodeNonMemEntry, isStreamRun, List.foldl_cons, isStreamStep,
          hchk.1.2, hchk.2, Bool.and_self, ↓reduceIte]
        change isStreamRun G s t (p.steps.map ISToken.pathStep ++ [.pathEnd])
          (.nonMemPath d c_d c_next v u seen s ⟨d.val, by omega⟩) = _
        rw [isStreamRun_encodePath_nonMem G s t d c_d c_next v u seen hslt p.steps s
          ⟨d.val, by omega⟩ hchk.1.1]
        have hfin : (⟨seen.val + 1, hslt⟩ : Fin (n + 1)) = c_d := Fin.ext hsc
        simp [isAdvanceNonMemU, hlast, hfin]
      · simp at hloop
  | rem + 1, u, seen, hrem, hsu, hloop => by
    have hlt : u.val + 1 < n := by omega
    let u' : Fin n := ⟨u.val + 1, hlt⟩
    rw [finRange_drop_cons u, if_pos hlt] at hloop ⊢
    simp only [List.flatMap_cons]
    rw [isStreamRun_append]
    simp only [verifyNonMemLoop] at hloop
    cases hu : nm.entries u with
    | none =>
      rw [hu] at hloop
      simp only [encodeNonMemEntry, isStreamRun, List.foldl_cons, List.foldl_nil,
        isStreamStep, isAdvanceNonMemU, hlt, ↓reduceDIte]
      exact isStreamRun_encodeNonMem_loop G s t d c_d c_next v nm rem u' seen
        (by simp [u']; omega) (by simp [u']; omega) hloop
    | some p =>
      rw [hu] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hchk
        have hslt : seen.val + 1 < n + 1 := by omega
        simp only [Bool.and_eq_true] at hchk
        have hstep : isStreamRun G s t (encodeNonMemEntry (some p))
            (.nonMemScan d c_d c_next v u seen) =
            .nonMemScan d c_d c_next v u' ⟨seen.val + 1, hslt⟩ := by
          simp only [encodeNonMemEntry, isStreamRun, List.foldl_cons, isStreamStep,
            hchk.1.2, hchk.2, Bool.and_self, ↓reduceIte]
          change isStreamRun G s t (p.steps.map ISToken.pathStep ++ [.pathEnd])
            (.nonMemPath d c_d c_next v u seen s ⟨d.val, by omega⟩) = _
          rw [isStreamRun_encodePath_nonMem G s t d c_d c_next v u seen hslt p.steps s
            ⟨d.val, by omega⟩ hchk.1.1]
          simp [isAdvanceNonMemU, hlt, u']
        rw [hstep]
        exact isStreamRun_encodeNonMem_loop G s t d c_d c_next v nm rem u' ⟨seen.val + 1, hslt⟩
          (by simp [u']; omega) (by simp [u']; omega) hloop
      · simp at hloop

private lemma isStreamRun_encodeFinal_loop {n : ℕ} (G : Digraph n) (s t : Fin n)
    (c_last : Fin (n + 1)) (nm : NonMemCert n (n - 1)) :
    ∀ (rem : ℕ) (u : Fin n) (seen : Fin (n + 1)),
      n - 1 - u.val = rem →
      seen.val ≤ u.val →
      verifyNonMemLoop G s (n - 1) t nm.entries ((List.finRange n).drop u.val) seen.val =
        some c_last.val →
      isStreamRun G s t
        (((List.finRange n).drop u.val).flatMap (fun x => encodeNonMemEntry (nm.entries x)))
        (.finalScan c_last u seen) =
        .accept
  | 0, u, seen, hrem, hsu, hloop => by
    have hlast : ¬ u.val + 1 < n := by omega
    rw [finRange_drop_cons u, if_neg hlast] at hloop ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [verifyNonMemLoop] at hloop
    cases hu : nm.entries u with
    | none =>
      rw [hu] at hloop
      have hsc : seen = c_last := Fin.ext (Option.some.inj hloop)
      simp [encodeNonMemEntry, isStreamRun, isStreamStep, isAdvanceFinalU, hlast, hsc]
    | some p =>
      rw [hu] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hchk
        have hsc : seen.val + 1 = c_last.val := Option.some.inj hloop
        have hslt : seen.val + 1 < n + 1 := by omega
        simp only [Bool.and_eq_true] at hchk
        simp only [encodeNonMemEntry, isStreamRun, List.foldl_cons, isStreamStep,
          hchk.1.2, hchk.2, Bool.and_self, ↓reduceIte]
        change isStreamRun G s t (p.steps.map ISToken.pathStep ++ [.pathEnd])
          (.finalPath c_last u seen s ⟨n - 1, by omega⟩) = _
        rw [isStreamRun_encodePath_final G s t c_last u seen hslt p.steps s
          ⟨n - 1, by omega⟩ hchk.1.1]
        have hfin : (⟨seen.val + 1, hslt⟩ : Fin (n + 1)) = c_last := Fin.ext hsc
        simp [isAdvanceFinalU, hlast, hfin]
      · simp at hloop
  | rem + 1, u, seen, hrem, hsu, hloop => by
    have hlt : u.val + 1 < n := by omega
    let u' : Fin n := ⟨u.val + 1, hlt⟩
    rw [finRange_drop_cons u, if_pos hlt] at hloop ⊢
    simp only [List.flatMap_cons]
    rw [isStreamRun_append]
    simp only [verifyNonMemLoop] at hloop
    cases hu : nm.entries u with
    | none =>
      rw [hu] at hloop
      simp only [encodeNonMemEntry, isStreamRun, List.foldl_cons, List.foldl_nil,
        isStreamStep, isAdvanceFinalU, hlt, ↓reduceDIte]
      exact isStreamRun_encodeFinal_loop G s t c_last nm rem u' seen
        (by simp [u']; omega) (by simp [u']; omega) hloop
    | some p =>
      rw [hu] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hchk
        have hslt : seen.val + 1 < n + 1 := by omega
        simp only [Bool.and_eq_true] at hchk
        have hstep : isStreamRun G s t (encodeNonMemEntry (some p))
            (.finalScan c_last u seen) =
            .finalScan c_last u' ⟨seen.val + 1, hslt⟩ := by
          simp only [encodeNonMemEntry, isStreamRun, List.foldl_cons, isStreamStep,
            hchk.1.2, hchk.2, Bool.and_self, ↓reduceIte]
          change isStreamRun G s t (p.steps.map ISToken.pathStep ++ [.pathEnd])
            (.finalPath c_last u seen s ⟨n - 1, by omega⟩) = _
          rw [isStreamRun_encodePath_final G s t c_last u seen hslt p.steps s
            ⟨n - 1, by omega⟩ hchk.1.1]
          simp [isAdvanceFinalU, hlt, u']
        rw [hstep]
        exact isStreamRun_encodeFinal_loop G s t c_last nm rem u' ⟨seen.val + 1, hslt⟩
          (by simp [u']; omega) (by simp [u']; omega) hloop
      · simp at hloop

private lemma isStreamRun_encodeNextCount_loop {n : ℕ} (G : Digraph n) (s t : Fin n)
    (d : Fin (n - 1)) (c_d c_target : Fin (n + 1)) (nc : NextCountCert n d.val) :
    ∀ (rem : ℕ) (v : Fin n) (c_next : Fin (n + 1)),
      n - 1 - v.val = rem →
      c_next.val ≤ v.val →
      verifyNextCountLoop G s d.val c_d.val nc.entries ((List.finRange n).drop v.val) c_next.val =
        some c_target.val →
      isStreamRun G s t
        (((List.finRange n).drop v.val).flatMap (fun x => encodeNextCountEntry (nc.entries x)))
        (.chooseV d c_d c_next v) =
        if hd : d.val + 1 < n - 1 then
          .chooseV ⟨d.val + 1, hd⟩ c_target ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩
        else
          .finalScan c_target ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩
  | 0, v, c_next, hrem, hcv, hloop => by
    have hlast : ¬ v.val + 1 < n := by omega
    rw [finRange_drop_cons v, if_neg hlast] at hloop ⊢
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [verifyNextCountLoop] at hloop
    cases hv : nc.entries v with
    | mem p =>
      rw [hv] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hvp
        have hct : c_next.val + 1 = c_target.val := Option.some.inj hloop
        have hclt : c_next.val + 1 < n + 1 := by omega
        simp only [encodeNextCountEntry, isStreamRun, List.foldl_cons, isStreamStep]
        change isStreamRun G s t (p.steps.map ISToken.pathStep ++ [.pathEnd])
          (.memPath d c_d c_next v s ⟨d.val + 1, by omega⟩) = _
        rw [isStreamRun_encodePath_mem G s t d c_d c_next v hclt p.steps s
          ⟨d.val + 1, by omega⟩ hvp]
        have hfin : (⟨c_next.val + 1, hclt⟩ : Fin (n + 1)) = c_target := Fin.ext hct
        simp [isAdvanceV, hlast, hfin]
      · simp at hloop
    | nonMem nm =>
      rw [hv] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hnm
        have hct : c_next = c_target := Fin.ext (Option.some.inj hloop)
        unfold verifyNonMem at hnm
        cases hnmLoop : verifyNonMemLoop G s d.val v nm.entries (List.finRange n) 0 with
        | none => simp [hnmLoop] at hnm
        | some seen =>
          rw [hnmLoop] at hnm
          have hsc : seen = c_d.val := beq_iff_eq.mp hnm
          subst hsc
          simp only [encodeNextCountEntry, isStreamRun, List.foldl_cons, isStreamStep]
          have hnmRun := isStreamRun_encodeNonMem_loop G s t d c_d c_next v nm (n - 1)
            ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩ (by simp) (by simp) (by simpa using hnmLoop)
          simpa [isStreamRun, encodeNonMem, isAdvanceV, hlast, hct] using hnmRun
      · simp at hloop
  | rem + 1, v, c_next, hrem, hcv, hloop => by
    have hlt : v.val + 1 < n := by omega
    let v' : Fin n := ⟨v.val + 1, hlt⟩
    rw [finRange_drop_cons v, if_pos hlt] at hloop ⊢
    simp only [List.flatMap_cons]
    rw [isStreamRun_append]
    simp only [verifyNextCountLoop] at hloop
    cases hv : nc.entries v with
    | mem p =>
      rw [hv] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hvp
        have hclt : c_next.val + 1 < n + 1 := by omega
        have hstep : isStreamRun G s t (encodeNextCountEntry (.mem p))
            (.chooseV d c_d c_next v) =
            .chooseV d c_d ⟨c_next.val + 1, hclt⟩ v' := by
          simp only [encodeNextCountEntry, isStreamRun, List.foldl_cons, isStreamStep]
          change isStreamRun G s t (p.steps.map ISToken.pathStep ++ [.pathEnd])
            (.memPath d c_d c_next v s ⟨d.val + 1, by omega⟩) = _
          rw [isStreamRun_encodePath_mem G s t d c_d c_next v hclt p.steps s
            ⟨d.val + 1, by omega⟩ hvp]
          simp [isAdvanceV, hlt, v']
        rw [hstep]
        exact isStreamRun_encodeNextCount_loop G s t d c_d c_target nc rem v'
          ⟨c_next.val + 1, hclt⟩ (by simp [v']; omega) (by simp [v']; omega) hloop
      · simp at hloop
    | nonMem nm =>
      rw [hv] at hloop
      dsimp only at hloop
      split at hloop
      · rename_i hnm
        unfold verifyNonMem at hnm
        cases hnmLoop : verifyNonMemLoop G s d.val v nm.entries (List.finRange n) 0 with
        | none => simp [hnmLoop] at hnm
        | some seen =>
          rw [hnmLoop] at hnm
          have hsc : seen = c_d.val := beq_iff_eq.mp hnm
          subst hsc
          have hstep : isStreamRun G s t (encodeNextCountEntry (.nonMem nm))
              (.chooseV d c_d c_next v) =
              .chooseV d c_d c_next v' := by
            simp only [encodeNextCountEntry, isStreamRun, List.foldl_cons, isStreamStep]
            have hnmRun := isStreamRun_encodeNonMem_loop G s t d c_d c_next v nm (n - 1)
              ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩ (by simp) (by simp) (by simpa using hnmLoop)
            simpa [isStreamRun, encodeNonMem, isAdvanceV, hlt, v'] using hnmRun
          rw [hstep]
          exact isStreamRun_encodeNextCount_loop G s t d c_d c_target nc rem v' c_next
            (by simp [v']; omega) (by simp [v']; omega) hloop
      · simp at hloop

private lemma isStreamRun_encodeChain {n : ℕ} (G : Digraph n) (s t : Fin n) (h0 : 0 < n - 1) :
    ∀ (rem : ℕ) (d : Fin (n - 1)),
      (n - 1) - 1 - d.val = rem →
      isStreamRun G s t
        (((List.finRange (n - 1)).drop d.val).flatMap
          (fun k => encodeNextCount ((mkUnreachCert G s).steps k)))
        (.chooseV d ⟨reachCount G d.val s, Nat.lt_succ_of_le (reachCount_le G d.val s)⟩
          ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩) =
        .finalScan ⟨reachCount G (n - 1) s, Nat.lt_succ_of_le (reachCount_le G (n - 1) s)⟩
          ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩
  | 0, d, hrem => by
    have hlast : ¬ d.val + 1 < n - 1 := by omega
    have hdn : d.val + 1 = n - 1 := by omega
    rw [finRange_drop_cons d, if_neg hlast]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hver := verifyNextCount_mkNextCountCert (G := G) (s := s) (d := d.val)
    unfold verifyNextCount at hver
    cases hloop : verifyNextCountLoop G s d.val (reachCount G d.val s)
        (mkNextCountCert G s d.val).entries (List.finRange n) 0 with
    | none => simp [hloop] at hver
    | some cnt =>
      rw [hloop] at hver
      have hcnt : cnt = reachCount G (d.val + 1) s := beq_iff_eq.mp hver
      subst hcnt
      let c_d : Fin (n + 1) := ⟨reachCount G d.val s, Nat.lt_succ_of_le (reachCount_le G d.val s)⟩
      let c_t : Fin (n + 1) :=
        ⟨reachCount G (d.val + 1) s, Nat.lt_succ_of_le (reachCount_le G (d.val + 1) s)⟩
      have hrun := isStreamRun_encodeNextCount_loop G s t d c_d c_t (mkNextCountCert G s d.val)
        (n - 1) ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩ (by simp) (by simp) (by simpa [c_d, c_t] using hloop)
      rw [dif_neg hlast] at hrun
      have hct : c_t = ⟨reachCount G (n - 1) s, Nat.lt_succ_of_le (reachCount_le G (n - 1) s)⟩ :=
        Fin.ext (by simp [c_t, hdn])
      simpa [encodeNextCount, mkUnreachCert, hct] using hrun
  | rem + 1, d, hrem => by
    have hlt : d.val + 1 < n - 1 := by omega
    let d' : Fin (n - 1) := ⟨d.val + 1, hlt⟩
    rw [finRange_drop_cons d, if_pos hlt]
    simp only [List.flatMap_cons]
    rw [isStreamRun_append]
    have hver := verifyNextCount_mkNextCountCert (G := G) (s := s) (d := d.val)
    unfold verifyNextCount at hver
    cases hloop : verifyNextCountLoop G s d.val (reachCount G d.val s)
        (mkNextCountCert G s d.val).entries (List.finRange n) 0 with
    | none => simp [hloop] at hver
    | some cnt =>
      rw [hloop] at hver
      have hcnt : cnt = reachCount G (d.val + 1) s := beq_iff_eq.mp hver
      subst hcnt
      let c_d : Fin (n + 1) := ⟨reachCount G d.val s, Nat.lt_succ_of_le (reachCount_le G d.val s)⟩
      let c_t : Fin (n + 1) :=
        ⟨reachCount G (d.val + 1) s, Nat.lt_succ_of_le (reachCount_le G (d.val + 1) s)⟩
      have hrun := isStreamRun_encodeNextCount_loop G s t d c_d c_t (mkNextCountCert G s d.val)
        (n - 1) ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩ (by simp) (by simp) (by simpa [c_d, c_t] using hloop)
      rw [dif_pos hlt] at hrun
      have hstep : isStreamRun G s t (encodeNextCount ((mkUnreachCert G s).steps d))
          (.chooseV d c_d ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩) =
          .chooseV d' c_t ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩ := by
        simpa [encodeNextCount, mkUnreachCert, d'] using hrun
      rw [hstep]
      exact isStreamRun_encodeChain G s t h0 rem d' (by simp [d']; omega)

/-- **Completeness of the One-Way Streaming Verifier**: if `t` is unreachable from `s`, then the
encoded inductive-counting certificate stream is accepted by `isStreamAccepts`. -/
theorem isStreamAccepts_complete {n : ℕ} {G : Digraph n} {s t : Fin n}
    (hunreach : ¬ Reachable G s t) :
    isStreamAccepts G s t (encodeUnreach (mkUnreachCert G s)) = true := by
  have hne : s ≠ t := by
    rintro rfl
    exact hunreach ⟨0, rfl⟩
  have h0 : 0 < n - 1 := by
    have : s.val ≠ t.val := fun h => hne (Fin.ext h)
    omega
  have hinit : isStreamInit s t =
      .chooseV ⟨0, h0⟩ ⟨reachCount G 0 s, Nat.lt_succ_of_le (reachCount_le G 0 s)⟩
        ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩ := by
    unfold isStreamInit
    have hbeq : (s == t) = false := beq_false_of_ne hne
    simp [hbeq, h0, reachCount_zero]
  have hchain := isStreamRun_encodeChain G s t h0 ((n - 1) - 1) ⟨0, h0⟩ (by simp)
  have hnot : t ∉ reachBall G (n - 1 + 1) s := by
    intro hmem
    exact hunreach ⟨n - 1 + 1, mem_reachBall.mp hmem⟩
  have hnmVer := verifyNonMem_mkNonMemCert (G := G) (s := s) (v := t) (d := n - 1) rfl hnot
  unfold verifyNonMem at hnmVer
  cases hnmLoop : verifyNonMemLoop G s (n - 1) t (mkNonMemCert G s (n - 1)).entries
      (List.finRange n) 0 with
  | none => simp [hnmLoop] at hnmVer
  | some seen =>
    rw [hnmLoop] at hnmVer
    have hsc : seen = reachCount G (n - 1) s := beq_iff_eq.mp hnmVer
    subst hsc
    let c_last : Fin (n + 1) :=
      ⟨reachCount G (n - 1) s, Nat.lt_succ_of_le (reachCount_le G (n - 1) s)⟩
    have hfinal := isStreamRun_encodeFinal_loop G s t c_last (mkNonMemCert G s (n - 1))
      (n - 1) ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩ (by simp) (by simp) (by simpa [c_last] using hnmLoop)
    unfold isStreamAccepts encodeUnreach
    rw [hinit, isStreamRun_append]
    have hchain' : isStreamRun G s t
        ((List.finRange (n - 1)).flatMap (fun d => encodeNextCount ((mkUnreachCert G s).steps d)))
        (.chooseV ⟨0, h0⟩ ⟨reachCount G 0 s, Nat.lt_succ_of_le (reachCount_le G 0 s)⟩
          ⟨0, Nat.succ_pos n⟩ ⟨0, s.pos⟩) =
        .finalScan c_last ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩ := by
      simpa [c_last] using hchain
    rw [hchain']
    have hfinal' : isStreamRun G s t (encodeNonMem (mkUnreachCert G s).finalNonMem)
        (.finalScan c_last ⟨0, s.pos⟩ ⟨0, Nat.succ_pos n⟩) = .accept := by
      simpa [encodeNonMem, mkUnreachCert] using hfinal
    rw [hfinal']
    rfl

/-- **Immerman–Szelepcsényi Theorem (`NL = coNL`, One-Way `O(log n)`-Space Streaming Form)**:
`t` is unreachable from `s` in `G` iff there exists a one-way token stream accepted by the
`O(log n)`-bit streaming verifier `ISStreamState n`. -/
theorem isStream_sound_and_complete {n : ℕ} (G : Digraph n) (s t : Fin n) :
    ¬ Reachable G s t ↔ ∃ stream : List (ISToken n), isStreamAccepts G s t stream = true :=
  ⟨fun h => ⟨encodeUnreach (mkUnreachCert G s), isStreamAccepts_complete h⟩,
   fun ⟨_, h⟩ => isStreamAccepts_sound h⟩

end ComplexityTheory
