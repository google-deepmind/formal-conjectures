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
# Conjecture 21.125

by I. Soroko (M. Bridson)

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.125.

- [HW08] F. Haglund and D. T. Wise, *Special cube complexes*, Geom. Funct. Anal. 17 (2008),
  1551--1620.
-/

@[expose] public section

namespace Kourovka.«21.125»

/-- The reduced word length $|g|$ of an element $g$ in the free group $F_m$ with respect to
its standard free basis. -/
def wordLength {m : ℕ} (g : FreeGroup (Fin m)) : ℕ :=
  (FreeGroup.toWord g).length

/-- An automorphism $\phi \in \mathrm{Aut}(F_m)$ has *polynomial growth of maximal degree
$m - 1$* if $\max_i |\phi^n(x_i)|$ grows at the rate $\Theta(n^{m-1})$ as $n \to \infty$. -/
def HasMaximalPolyGrowth (m : ℕ) (φ : MulAut (FreeGroup (Fin m))) : Prop :=
  ∃ (c₁ c₂ : ℝ) (N : ℕ),
    0 < c₁ ∧ 0 < c₂ ∧
    ∀ n : ℕ, N ≤ n →
      let L : ℝ := ((Finset.univ : Finset (Fin m)).sup
        (fun i => wordLength ((φ ^ n) (FreeGroup.of i))) : ℕ)
      c₁ * (n : ℝ) ^ (m - 1) ≤ L ∧ L ≤ c₂ * (n : ℝ) ^ (m - 1)

/-- The homomorphism $\mathbb{Z} \to \mathrm{Aut}(F_m)$ sending $k \mapsto \phi^k$,
used to form the free-by-cyclic semidirect product $F_m \rtimes_\phi \mathbb{Z}$. -/
def zpowAutHom {m : ℕ} (φ : MulAut (FreeGroup (Fin m))) :
    Multiplicative ℤ →* MulAut (FreeGroup (Fin m)) where
  toFun k := φ ^ (Multiplicative.toAdd k)
  map_one' := by simp
  map_mul' a b := by
    simp [toAdd_mul, zpow_add]

/-- The free-by-cyclic group $F_m \rtimes_\phi \mathbb{Z}$. -/
abbrev FreeByCyclic (m : ℕ) (φ : MulAut (FreeGroup (Fin m))) : Type :=
  SemidirectProduct (FreeGroup (Fin m)) (Multiplicative ℤ) (zpowAutHom φ)

/-- The Hydra group $G_m = \langle a_1, \dots, a_m, t \mid t^{-1} a_1 t = a_1,\;
t^{-1} a_i t = a_i a_{i-1} \text{ for all } i > 1 \rangle$. -/
abbrev HydraGroup (m : ℕ) : Type :=
  PresentedGroup
    { w : FreeGroup (Fin m ⊕ Unit) |
        let t : FreeGroup (Fin m ⊕ Unit) := FreeGroup.of (Sum.inr ())
        let a : Fin m → FreeGroup (Fin m ⊕ Unit) := fun i => FreeGroup.of (Sum.inl i)
        (∃ h0 : 0 < m, w = t⁻¹ * a ⟨0, h0⟩ * t * (a ⟨0, h0⟩)⁻¹) ∨
        (∃ (i : ℕ) (hi : i + 1 < m),
          w = t⁻¹ * a ⟨i + 1, hi⟩ * t * (a ⟨i + 1, hi⟩ * a ⟨i, Nat.lt_of_succ_lt hi⟩)⁻¹) }

/-- A combinatorial cube complex, presented by cubical face maps satisfying the cubical
identities. -/
structure CubeComplex where
  cell : ℕ → Type
  face : ∀ {n : ℕ}, cell (n + 1) → Fin (n + 1) → Bool → cell n
  face_comm : ∀ {n : ℕ} (c : cell (n + 2)) (i j : Fin (n + 2)) (ε δ : Bool),
    ∀ (hij : i < j),
      face (face c j δ) (i.castLT (by
        have : (j : ℕ) < n + 2 := j.isLt
        have : (i : ℕ) < j := hij
        omega)) ε =
        face (face c i ε) (j.pred (by
          intro h
          have : (i : ℕ) < j := hij
          have : (j : ℕ) = 0 := by simp [h]
          omega)) δ

namespace CubeComplex

/-- An oriented edge. -/
structure Step (X : CubeComplex) where
  edge : X.cell 1
  fwd : Bool

variable (X : CubeComplex)

/-- Initial vertex of an oriented edge. -/
def stepStart (s : Step X) : X.cell 0 :=
  if s.fwd then X.face s.edge 0 false else X.face s.edge 0 true

/-- Terminal vertex of an oriented edge. -/
def stepEnd (s : Step X) : X.cell 0 :=
  if s.fwd then X.face s.edge 0 true else X.face s.edge 0 false

/-- Reverse an oriented edge. -/
def stepRev (s : Step X) : Step X := ⟨s.edge, !s.fwd⟩

/-- The edges of a path are consecutive. -/
def IsChain : List (Step X) → Prop
  | [] => True
  | [_] => True
  | s :: t :: rest => stepEnd X s = stepStart X t ∧ IsChain (t :: rest)

/-- Starting vertex of a path, or the given fallback for the empty path. -/
def pathStart (fallback : X.cell 0) : List (Step X) → X.cell 0
  | [] => fallback
  | s :: _ => stepStart X s

/-- Ending vertex of a path, or the given fallback for the empty path. -/
def pathEnd (fallback : X.cell 0) : List (Step X) → X.cell 0
  | [] => fallback
  | [s] => stepEnd X s
  | _ :: t :: rest => pathEnd fallback (t :: rest)

/-- A loop based at $v$. -/
def IsLoop (v : X.cell 0) (p : List (Step X)) : Prop :=
  IsChain X p ∧ pathStart X v p = v ∧ pathEnd X v p = v

/-- Positive traversal of the side of a square on which coordinate $i$ is fixed to
$\varepsilon$. -/
def side (q : X.cell 2) (i : Fin 2) (ε : Bool) : Step X :=
  ⟨X.face q i ε, true⟩

/-- Elementary homotopies of edge paths: free cancellation and passing across a square. -/
inductive Homotopic : List (Step X) → List (Step X) → Prop
  | refl (p : List (Step X)) : Homotopic p p
  | symm {p q : List (Step X)} : Homotopic p q → Homotopic q p
  | trans {p q r : List (Step X)} : Homotopic p q → Homotopic q r → Homotopic p r
  | cancel (pre suf : List (Step X)) (s : Step X) :
      Homotopic (pre ++ s :: stepRev X s :: suf) (pre ++ suf)
  | square (pre suf : List (Step X)) (q : X.cell 2) :
      Homotopic
        (pre ++ [side X q 1 false, side X q 0 true] ++ suf)
        (pre ++ [side X q 0 false, side X q 1 true] ++ suf)
  | squareRev (pre suf : List (Step X)) (q : X.cell 2) :
      Homotopic
        (pre ++ [stepRev X (side X q 0 true), stepRev X (side X q 1 false)] ++ suf)
        (pre ++ [stepRev X (side X q 1 true), stepRev X (side X q 0 false)] ++ suf)

end CubeComplex

namespace CubeComplex

variable (X : CubeComplex)

/-- Loops based at a vertex. -/
def Loop (v : X.cell 0) : Type := {p : List (Step X) // IsLoop X v p}

/-- Homotopy of based loops. -/
def LoopHomotopic (v : X.cell 0) (p q : Loop X v) : Prop :=
  X.Homotopic p.1 q.1

@[category API, AMS 20]
lemma homotopic_equiv (v : X.cell 0) : Equivalence (LoopHomotopic X v) where
  refl p := Homotopic.refl (X := X) p.1
  symm h := Homotopic.symm (X := X) h
  trans h₁ h₂ := Homotopic.trans (X := X) h₁ h₂

instance loopSetoid (v : X.cell 0) : Setoid (Loop X v) where
  r := LoopHomotopic X v
  iseqv := homotopic_equiv X v

/-- The fundamental group as homotopy classes of based loops, before the group structure. -/
def PiOne (v : X.cell 0) : Type := Quotient (loopSetoid X v)

end CubeComplex

namespace CubeComplex
variable (X : CubeComplex)

@[category API, AMS 20]
lemma chain_append {p q : List (Step X)} (hp : IsChain X p) (hq : IsChain X q)
    (h : ∀ s t, p.getLast? = some s → q.head? = some t → stepEnd X s = stepStart X t) :
    IsChain X (p ++ q) := by
  induction p with
  | nil => simpa using hq
  | cons s rest ih =>
    cases rest with
    | nil =>
      cases q with
      | nil => simp [IsChain]
      | cons t qt =>
        simp only [List.cons_append, List.nil_append, IsChain]
        refine ⟨h s t (by simp) (by simp), hq⟩
    | cons u rest =>
      simp only [List.cons_append, IsChain] at hp ⊢
      refine ⟨hp.1, ih hp.2 ?_⟩
      intro s' t hs ht
      apply h s' t
      · simpa using hs
      · exact ht

@[category API, AMS 20]
lemma pathEnd_append (v : X.cell 0) (p q : List (Step X)) (hq : q ≠ []) :
    pathEnd X v (p ++ q) = pathEnd X v q := by
  induction p with
  | nil => simp
  | cons s rest ih =>
    cases rest with
    | nil =>
      cases q with
      | nil => exact (hq rfl).elim
      | cons t qt =>
        cases qt with
        | nil => simp [pathEnd]
        | cons u us => simp [pathEnd]
    | cons u us =>
      simpa [pathEnd] using ih

@[category API, AMS 20]
lemma pathStart_append (v : X.cell 0) (p q : List (Step X)) (hp : p ≠ []) :
    pathStart X v (p ++ q) = pathStart X v p := by
  cases p with
  | nil => exact (hp rfl).elim
  | cons s rest => simp [pathStart]

@[category API, AMS 20]
lemma pathEnd_getLast (v : X.cell 0) {p : List (Step X)} {s : Step X}
    (h : p.getLast? = some s) : pathEnd X v p = stepEnd X s := by
  induction p with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp at h
      subst h
      simp [pathEnd]
    | cons b rest =>
      have h' : (b :: rest).getLast? = some s := by
        simpa using h
      simpa [pathEnd] using ih h'

@[category API, AMS 20]
lemma pathStart_head (v : X.cell 0) {p : List (Step X)} {s : Step X}
    (h : p.head? = some s) : pathStart X v p = stepStart X s := by
  cases p with
  | nil => simp at h
  | cons a rest =>
    simp at h
    subst h
    simp [pathStart]

@[category API, AMS 20]
lemma loop_append (v : X.cell 0) (p q : Loop X v) : IsLoop X v (p.1 ++ q.1) := by
  rcases p with ⟨p, hp⟩
  rcases q with ⟨q, hq⟩
  rcases hp with ⟨hpc, hps, hpe⟩
  rcases hq with ⟨hqc, hqs, hqe⟩
  refine ⟨?_, ?_, ?_⟩
  · apply chain_append X hpc hqc
    intro s t hs ht
    have hs' : stepEnd X s = v := by
      have := pathEnd_getLast X v hs
      exact this.symm.trans hpe
    have ht' : stepStart X t = v := by
      have := pathStart_head X v ht
      exact this.symm.trans hqs
    exact hs'.trans ht'.symm
  · by_cases hp0 : p = []
    · subst hp0
      simpa using hqs
    · have := pathStart_append X v p q hp0
      exact this.trans hps
  · by_cases hq0 : q = []
    · subst hq0
      simpa using hpe
    · have := pathEnd_append X v p q hq0
      exact this.trans hqe

end CubeComplex

namespace CubeComplex
variable (X : CubeComplex)

@[category API, AMS 20]
lemma homotopic_append_left {p q : List (Step X)} (h : X.Homotopic p q) (r : List (Step X)) :
    X.Homotopic (p ++ r) (q ++ r) := by
  induction h with
  | refl p => exact Homotopic.refl _
  | symm h ih => exact Homotopic.symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact Homotopic.trans ih₁ ih₂
  | cancel pre suf s =>
    simpa [List.append_assoc] using Homotopic.cancel (X := X) pre (suf ++ r) s
  | square pre suf q =>
    simpa [List.append_assoc] using Homotopic.square (X := X) pre (suf ++ r) q
  | squareRev pre suf q =>
    simpa [List.append_assoc] using Homotopic.squareRev (X := X) pre (suf ++ r) q

@[category API, AMS 20]
lemma homotopic_append_right (r : List (Step X)) {p q : List (Step X)} (h : X.Homotopic p q) :
    X.Homotopic (r ++ p) (r ++ q) := by
  induction h with
  | refl p => exact Homotopic.refl _
  | symm h ih => exact Homotopic.symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact Homotopic.trans ih₁ ih₂
  | cancel pre suf s =>
    simpa [List.append_assoc] using Homotopic.cancel (X := X) (r ++ pre) suf s
  | square pre suf q =>
    simpa [List.append_assoc] using Homotopic.square (X := X) (r ++ pre) suf q
  | squareRev pre suf q =>
    simpa [List.append_assoc] using Homotopic.squareRev (X := X) (r ++ pre) suf q

/-- Reverse a path. -/
def reversePath (p : List (Step X)) : List (Step X) :=
  (p.map (stepRev X)).reverse

end CubeComplex

namespace CubeComplex
variable (X : CubeComplex)

def Loop.mul (v : X.cell 0) (p q : Loop X v) : Loop X v :=
  ⟨p.1 ++ q.1, loop_append X v p q⟩

@[category API, AMS 20]
lemma loop_mul_congr (v : X.cell 0) {p p' q q' : Loop X v}
    (hp : LoopHomotopic X v p p') (hq : LoopHomotopic X v q q') :
    LoopHomotopic X v (Loop.mul X v p q) (Loop.mul X v p' q') := by
  exact Homotopic.trans (homotopic_append_left X hp q.1)
    (homotopic_append_right X p'.1 hq)

def PiOne.mul (v : X.cell 0) : PiOne X v → PiOne X v → PiOne X v :=
  Quotient.map₂ (Loop.mul X v) (fun _ _ hp _ _ hq => loop_mul_congr X v hp hq)

@[category API, AMS 20]
lemma reversePath_append (p q : List (Step X)) :
    reversePath X (p ++ q) = reversePath X q ++ reversePath X p := by
  simp [reversePath, List.map_append, List.reverse_append]

@[category API, AMS 20]
lemma stepRev_rev (s : Step X) : stepRev X (stepRev X s) = s := by
  cases s with
  | mk e f => simp [stepRev]

@[category API, AMS 20]
lemma reversePath_reversePath (p : List (Step X)) : reversePath X (reversePath X p) = p := by
  simp [reversePath, List.map_reverse, List.map_map]
  induction p with
  | nil => rfl
  | cons s rest ih => simp [stepRev_rev, ih]

@[category API, AMS 20]
lemma stepEnd_rev (s : Step X) : stepEnd X (stepRev X s) = stepStart X s := by
  cases s with
  | mk e f => cases f <;> simp [stepRev, stepEnd, stepStart]

@[category API, AMS 20]
lemma stepStart_rev (s : Step X) : stepStart X (stepRev X s) = stepEnd X s := by
  cases s with
  | mk e f => cases f <;> simp [stepRev, stepEnd, stepStart]

end CubeComplex

namespace CubeComplex
variable (X : CubeComplex)

@[category API, AMS 20]
lemma chain_reverse {p : List (Step X)} (hp : IsChain X p) : IsChain X (reversePath X p) := by
  induction p with
  | nil => simp [reversePath, IsChain]
  | cons s rest ih =>
    cases rest with
    | nil => simp [reversePath, IsChain]
    | cons t rest =>
      simp only [IsChain] at hp
      have ih' := ih hp.2
      have hrev : reversePath X (s :: t :: rest) =
          reversePath X (t :: rest) ++ [stepRev X s] := by
        simp [reversePath]
      rw [hrev]
      apply chain_append X ih'
      · simp [IsChain]
      · intro a b ha hb
        simp at hb
        subst hb
        have hlast : (reversePath X (t :: rest)).getLast? = some (stepRev X t) := by
          simp [reversePath]
        have : a = stepRev X t := by
          rw [hlast] at ha
          exact (Option.some.inj ha).symm
        subst this
        have hend : stepEnd X (stepRev X t) = stepStart X t := stepEnd_rev X t
        have hst : stepEnd X s = stepStart X t := hp.1
        have hstart : stepStart X (stepRev X s) = stepEnd X s := stepStart_rev X s
        rw [hend, hstart, hst]

@[category API, AMS 20]
lemma pathStart_reverse_nonempty (v : X.cell 0) {p : List (Step X)} (hp : p ≠ []) :
    pathStart X v (reversePath X p) = stepEnd X (p.getLast (by simpa using hp)) := by
  have hrev : reversePath X p ≠ [] := by
    simpa [reversePath] using hp
  have hhead : (reversePath X p).head? = some (stepRev X (p.getLast (by simpa using hp))) := by
    simp [reversePath, List.head?_reverse, List.getLast?_eq_some_getLast (by simpa using hp)]
  have := pathStart_head X v hhead
  rw [this, stepStart_rev]

@[category API, AMS 20]
lemma pathEnd_reverse_nonempty (v : X.cell 0) {p : List (Step X)} (hp : p ≠ []) :
    pathEnd X v (reversePath X p) = stepStart X (p.head (by simpa using hp)) := by
  have hlast : (reversePath X p).getLast? = some (stepRev X (p.head (by simpa using hp))) := by
    simp [reversePath, List.getLast?_reverse, List.head?_eq_some_head (by simpa using hp)]
  have := pathEnd_getLast X v hlast
  rw [this, stepEnd_rev]

@[category API, AMS 20]
lemma loop_reverse (v : X.cell 0) (p : Loop X v) : IsLoop X v (reversePath X p.1) := by
  rcases p with ⟨p, hp⟩
  rcases hp with ⟨hc, hs, he⟩
  refine ⟨chain_reverse X hc, ?_, ?_⟩
  · by_cases h0 : p = []
    · subst h0
      simp [reversePath, pathStart]
    · have h1 := pathStart_reverse_nonempty X v h0
      have hlast : p.getLast? = some (p.getLast (by simpa using h0)) := by
        simp [List.getLast?_eq_some_getLast (by simpa using h0)]
      have h2 := pathEnd_getLast X v hlast
      exact h1.trans (h2.symm.trans he)
  · by_cases h0 : p = []
    · subst h0
      simp [reversePath, pathEnd]
    · have h1 := pathEnd_reverse_nonempty X v h0
      have hhead : p.head? = some (p.head (by simpa using h0)) := by
        simp [List.head?_eq_some_head (by simpa using h0)]
      have h2 := pathStart_head X v hhead
      exact h1.trans (h2.symm.trans hs)

end CubeComplex

namespace CubeComplex
variable (X : CubeComplex)

@[category API, AMS 20]
lemma cancel_reverse (p : List (Step X)) : X.Homotopic (p ++ reversePath X p) [] := by
  induction p with
  | nil => exact Homotopic.refl _
  | cons s rest ih =>
    have hshape : (s :: rest) ++ reversePath X (s :: rest) =
        s :: (rest ++ reversePath X rest) ++ [stepRev X s] := by
      simp [reversePath, List.append_assoc]
    rw [hshape]
    have hmid : X.Homotopic (s :: (rest ++ reversePath X rest) ++ [stepRev X s])
        (s :: ([] : List (Step X)) ++ [stepRev X s]) := by
      have := homotopic_append_right X [s] (homotopic_append_left X ih [stepRev X s])
      simpa using this
    have hcancel : X.Homotopic ([s, stepRev X s]) [] := by
      simpa using Homotopic.cancel (X := X) [] [] s
    exact Homotopic.trans hmid (by simpa using hcancel)

@[category API, AMS 20]
lemma cancel_reverse_left (p : List (Step X)) :
    X.Homotopic (reversePath X p ++ p) [] := by
  simpa [reversePath_reversePath] using cancel_reverse X (reversePath X p)

end CubeComplex

namespace CubeComplex
variable (X : CubeComplex)

def Loop.one (v : X.cell 0) : Loop X v :=
  ⟨[], by simp [IsLoop, IsChain, pathStart, pathEnd]⟩

def Loop.inv (v : X.cell 0) (p : Loop X v) : Loop X v :=
  ⟨reversePath X p.1, loop_reverse X v p⟩

@[category API, AMS 20]
lemma homotopic_reverse {p q : List (Step X)} (h : X.Homotopic p q) :
    X.Homotopic (reversePath X p) (reversePath X q) := by
  induction h with
  | refl p => exact Homotopic.refl _
  | symm h ih => exact Homotopic.symm ih
  | trans h₁ h₂ ih₁ ih₂ => exact Homotopic.trans ih₁ ih₂
  | cancel pre suf s =>
    have hleft : reversePath X (pre ++ s :: stepRev X s :: suf) =
        reversePath X suf ++ s :: stepRev X s :: reversePath X pre := by
      simp [reversePath, stepRev_rev, List.append_assoc]
    have hright : reversePath X (pre ++ suf) =
        reversePath X suf ++ reversePath X pre := reversePath_append X pre suf
    rw [hleft, hright]
    exact Homotopic.cancel (X := X) (reversePath X suf) (reversePath X pre) s
  | square pre suf q =>
    have hleft : reversePath X (pre ++ [side X q 1 false, side X q 0 true] ++ suf) =
        reversePath X suf ++
          [stepRev X (side X q 0 true), stepRev X (side X q 1 false)] ++
          reversePath X pre := by
      simp [reversePath, List.append_assoc]
    have hright : reversePath X (pre ++ [side X q 0 false, side X q 1 true] ++ suf) =
        reversePath X suf ++
          [stepRev X (side X q 1 true), stepRev X (side X q 0 false)] ++
          reversePath X pre := by
      simp [reversePath, List.append_assoc]
    rw [hleft, hright]
    exact Homotopic.squareRev (X := X) (reversePath X suf) (reversePath X pre) q
  | squareRev pre suf q =>
    have hleft : reversePath X
        (pre ++ [stepRev X (side X q 0 true), stepRev X (side X q 1 false)] ++ suf) =
        reversePath X suf ++ [side X q 1 false, side X q 0 true] ++ reversePath X pre := by
      simp [reversePath, stepRev_rev, List.append_assoc]
    have hright : reversePath X
        (pre ++ [stepRev X (side X q 1 true), stepRev X (side X q 0 false)] ++ suf) =
        reversePath X suf ++ [side X q 0 false, side X q 1 true] ++ reversePath X pre := by
      simp [reversePath, stepRev_rev, List.append_assoc]
    rw [hleft, hright]
    exact Homotopic.square (X := X) (reversePath X suf) (reversePath X pre) q

@[category API, AMS 20]
lemma loop_inv_congr (v : X.cell 0) {p q : Loop X v} (h : LoopHomotopic X v p q) :
    LoopHomotopic X v (Loop.inv X v p) (Loop.inv X v q) :=
  homotopic_reverse X h

noncomputable instance piOneGroup (v : X.cell 0) : Group (PiOne X v) where
  mul := PiOne.mul X v
  one := Quotient.mk _ (Loop.one X v)
  inv := Quotient.map (Loop.inv X v) (fun _ _ h => loop_inv_congr X v h)
  mul_assoc a b c := by
    refine Quotient.inductionOn₃ a b c ?_
    intro p q r
    apply Quotient.sound
    simp [Loop.mul, List.append_assoc]
    exact Homotopic.refl _
  one_mul a := by
    refine Quotient.inductionOn a ?_
    intro p
    apply Quotient.sound
    simp [Loop.mul, Loop.one]
    exact Homotopic.refl _
  mul_one a := by
    refine Quotient.inductionOn a ?_
    intro p
    apply Quotient.sound
    simp [Loop.mul, Loop.one]
    exact Homotopic.refl _
  inv_mul_cancel a := by
    refine Quotient.inductionOn a ?_
    intro p
    apply Quotient.sound
    change X.Homotopic (reversePath X p.1 ++ p.1) []
    exact cancel_reverse_left X p.1

end CubeComplex

namespace CubeComplex
variable (X : CubeComplex)

/-- Endpoints of an edge. -/
def endpoints (e : X.cell 1) : Set (X.cell 0) :=
  {X.face e 0 false, X.face e 0 true}

/-- Two edges share a vertex. -/
def ShareVertex (e f : X.cell 1) : Prop :=
  (endpoints X e ∩ endpoints X f).Nonempty

/-- Opposite edges of a square, dual to the same hyperplane. -/
def Opposite (e f : X.cell 1) : Prop :=
  ∃ (q : X.cell 2) (i : Fin 2),
    (e = X.face q i false ∧ f = X.face q i true) ∨
    (e = X.face q i true ∧ f = X.face q i false)

/-- Edges of a square that meet at a corner. -/
def AdjacentInSquare (e f : X.cell 1) : Prop :=
  ∃ (q : X.cell 2) (ε δ : Bool),
    (e = X.face q 0 ε ∧ f = X.face q 1 δ) ∨
    (e = X.face q 1 δ ∧ f = X.face q 0 ε)

/-- The hyperplane relation on edges. -/
def SameHyperplane (e f : X.cell 1) : Prop :=
  Relation.EqvGen (Opposite X) e f

/-- Some square is crossed by both hyperplanes. -/
def HyperplanesCross (e f : X.cell 1) : Prop :=
  ∃ q : X.cell 2,
    SameHyperplane X e (X.face q 0 false) ∧
    SameHyperplane X f (X.face q 1 false)

/-- The two edges lie in a common square. -/
def SpanSquare (e f : X.cell 1) : Prop :=
  e = f ∨ Opposite X e f ∨ AdjacentInSquare X e f

/-- Embedded hyperplanes: no square has two adjacent edges dual to one hyperplane. -/
def HyperplanesEmbedded : Prop :=
  ∀ (q : X.cell 2) (ε δ : Bool),
    ¬ SameHyperplane X (X.face q 0 ε) (X.face q 1 δ)

/-- Orientation transport across opposite edges of a square preserves the forward bit. -/
def OrientStep (a b : X.cell 1 × Bool) : Prop :=
  ∃ (q : X.cell 2) (i : Fin 2),
    ((a.1 = X.face q i false ∧ b.1 = X.face q i true) ∨
      (a.1 = X.face q i true ∧ b.1 = X.face q i false)) ∧
    a.2 = b.2

/-- A hyperplane is two-sided if orientation transport never reverses an edge. -/
def TwoSided (e : X.cell 1) : Prop :=
  ¬ Relation.EqvGen (OrientStep X) (e, true) (e, false)

def AllTwoSided : Prop :=
  ∀ e : X.cell 1, TwoSided X e

/-- Coorientation transported from a chosen orientation of the hyperplane through the root. -/
def Cooriented (root : X.cell 1) (e : X.cell 1) (b : Bool) : Prop :=
  Relation.EqvGen (OrientStep X) (root, true) (e, b)

/-- An edge points toward a vertex when its cooriented direction ends there. -/
def PointsToward (root e : X.cell 1) (x : X.cell 0) : Prop :=
  (Cooriented X root e true ∧ X.face e 0 true = x) ∨
  (Cooriented X root e false ∧ X.face e 0 false = x)

/-- Direct self-osculation of the hyperplane through the root edge. -/
def DirectSelfOsculation (root : X.cell 1) : Prop :=
  ∃ e f : X.cell 1, e ≠ f ∧
    SameHyperplane X root e ∧ SameHyperplane X root f ∧
    ∃ x : X.cell 0, x ∈ endpoints X e ∧ x ∈ endpoints X f ∧
      ¬ SpanSquare X e f ∧
      (PointsToward X root e x ↔ PointsToward X root f x)

def NoDirectSelfOsculation : Prop :=
  ∀ root : X.cell 1, ¬ DirectSelfOsculation X root

/-- Inter-osculation: two crossing hyperplanes are dual to edges that meet but do not span
a square. -/
def InterOsculation : Prop :=
  ∃ e f : X.cell 1,
    HyperplanesCross X e f ∧
    ¬ SameHyperplane X e f ∧
    ∃ e' f' : X.cell 1,
      SameHyperplane X e e' ∧ SameHyperplane X f f' ∧
      ShareVertex X e' f' ∧ ¬ SpanSquare X e' f'

/-- A special cube complex: embedded two-sided hyperplanes, with no direct self-osculation
and no inter-osculation. -/
def IsSpecial : Prop :=
  HyperplanesEmbedded X ∧ AllTwoSided X ∧ NoDirectSelfOsculation X ∧ ¬ InterOsculation X

/-- A group is virtually special if a finite-index subgroup is the fundamental group of a
special cube complex. -/
def IsVirtuallySpecialGroup (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧
    ∃ (Y : CubeComplex) (v : Y.cell 0), IsSpecial Y ∧ Nonempty (H ≃* PiOne Y v)

end CubeComplex

/--
Let $F_m$ be a free group of rank $m \ge 1$ and let $\phi \in \mathrm{Aut}(F_m)$ be a
polynomially growing automorphism of maximal degree $m - 1$. Is the free-by-cyclic group
$F_m \rtimes_\phi \mathbb{Z}$ virtually special?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_125_a :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ (φ : MulAut (FreeGroup (Fin m))),
        HasMaximalPolyGrowth m φ →
          CubeComplex.IsVirtuallySpecialGroup (FreeByCyclic m φ) := by
  sorry

/--
In particular, are the Hydra groups
$G_m = \langle a_1, \dots, a_m, t \mid t^{-1} a_1 t = a_1,\;
t^{-1} a_i t = a_i a_{i-1} \text{ for all } i > 1 \rangle$
virtually special for all $m \ge 1$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_125_b :
    ∀ (m : ℕ), 1 ≤ m → CubeComplex.IsVirtuallySpecialGroup (HydraGroup m) := by
  sorry

end Kourovka.«21.125»
