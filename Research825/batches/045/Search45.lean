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
import Std

namespace Search45

abbrev Bits := List Bool
abbrev Encoder := Bits → Bits
abbrev Decoder := Bits × Bits → Bits
abbrev Verifier := Bits × Bits → Bool
abbrev Bound := Nat → Nat

def pick {A : Type} (f g : Bits → A) : Bits → A
  | [] => f []
  | false :: x => f x
  | true :: x => g x

def mux {A : Type} (f g : Bits × Bits → A) : Bits × Bits → A :=
  fun z => pick (fun x => f (x,z.2)) (fun x => g (x,z.2)) z.1

def checkLen (R : Verifier) (p : Bound) : Verifier :=
  fun z => decide (z.2.length ≤ p z.1.length) && R z

structure Model where
  enc : Encoder → Prop
  dec : Decoder → Prop
  ver : Verifier → Prop
  bound : Bound → Prop
  mono : ∀ {p}, bound p → ∀ {i j}, i ≤ j → p i ≤ p j
  add : ∀ {p q}, bound p → bound q → bound (fun n => p n + q n)
  tag : ∀ b, enc (fun x => b :: x)
  snd : dec Prod.snd
  comp : ∀ {f g}, enc f → enc g → enc (fun x => g (f x))
  back : ∀ {f u v}, enc f → dec u → dec v → dec (fun z => u (z.1, v (f z.1,z.2)))
  branch : ∀ {f g}, enc f → enc g → enc (pick f g)
  branchDec : ∀ {u v}, dec u → dec v → dec (mux u v)
  branchVer : ∀ {R S}, ver R → ver S → ver (mux R S)
  guard : ∀ {R p}, ver R → bound p → ver (checkLen R p)

structure Problem (M : Model) where
  R : Verifier
  p : Bound
  fast : M.ver R
  cap : M.bound p
  total : ∀ x, ∃ y : Bits, y.length ≤ p x.length ∧ R (x,y) = true

variable {M : Model} {S T U : Problem M}

def Good (P : Problem M) (x y : Bits) : Prop :=
  y.length ≤ P.p x.length ∧ P.R (x,y) = true

def Red (P Q : Problem M) : Prop :=
  ∃ (f : Encoder) (g : Decoder), M.enc f ∧ M.dec g ∧
    ∀ x y, Good Q (f x) y → Good P x (g (x,y))

theorem trans (h : Red S T) (k : Red T U) : Red S U := by
  obtain ⟨f,u,hf,hu,a⟩ := h
  obtain ⟨g,v,hg,hv,b⟩ := k
  exact ⟨_, _, M.comp hf hg, M.back hf hu hv, fun x y hy => a x _ (b (f x) y hy)⟩

theorem guarded (P : Problem M) (x y : Bits) :
    checkLen P.R P.p (x,y) = true ↔ Good P x y := by
  simp [checkLen, Good]

def SumProblem (P Q : Problem M) : Problem M where
  R := mux (checkLen P.R P.p) (checkLen Q.R Q.p)
  p := fun n => P.p n + Q.p n
  fast := M.branchVer (M.guard P.fast P.cap) (M.guard Q.fast Q.cap)
  cap := M.add P.cap Q.cap
  total := by
    intro x
    cases x with
    | nil =>
      obtain ⟨y,h⟩ := P.total []
      exact ⟨y, Nat.le_trans h.1 (Nat.le_add_right _ _), (guarded P [] y).mpr h⟩
    | cons b x =>
      cases b with
      | false =>
        obtain ⟨y,h⟩ := P.total x
        exact ⟨y, Nat.le_trans (Nat.le_trans h.1 (M.mono P.cap (Nat.le_succ _)))
          (Nat.le_add_right _ _), (guarded P x y).mpr h⟩
      | true =>
        obtain ⟨y,h⟩ := Q.total x
        exact ⟨y, Nat.le_trans (Nat.le_trans h.1 (M.mono Q.cap (Nat.le_succ _)))
          (Nat.le_add_left _ _), (guarded Q x y).mpr h⟩

theorem first (P Q : Problem M) : Red P (SumProblem P Q) :=
  ⟨_, _, M.tag false, M.snd, fun x y h => (guarded P x y).mp h.2⟩

theorem second (P Q : Problem M) : Red Q (SumProblem P Q) :=
  ⟨_, _, M.tag true, M.snd, fun x y h => (guarded Q x y).mp h.2⟩

theorem least (h : Red S U) (k : Red T U) : Red (SumProblem S T) U := by
  obtain ⟨f,u,hf,hu,a⟩ := h
  obtain ⟨g,v,hg,hv,b⟩ := k
  refine ⟨_, _, M.branch hf hg, M.branchDec hu hv, ?_⟩
  intro z y hy
  cases z with
  | nil =>
    have w := a [] y hy
    exact ⟨Nat.le_trans w.1 (Nat.le_add_right _ _), (guarded S [] _).mpr w⟩
  | cons t x =>
    cases t with
    | false =>
      have w := a x y hy
      exact ⟨Nat.le_trans (Nat.le_trans w.1 (M.mono S.cap (Nat.le_succ _)))
        (Nat.le_add_right _ _), (guarded S x _).mpr w⟩
    | true =>
      have w := b x y hy
      exact ⟨Nat.le_trans (Nat.le_trans w.1 (M.mono T.cap (Nat.le_succ _)))
        (Nat.le_add_left _ _), (guarded T x _).mpr w⟩

theorem joinLaw : Red (SumProblem S T) U ↔ Red S U ∧ Red T U :=
  ⟨fun h => ⟨trans (first S T) h, trans (second S T) h⟩, fun h => least h.1 h.2⟩

theorem strict (M : Model) :
    (¬∃ T : Problem M, ∀ S, Red S T) ↔
    ∀ T : Problem M, ∃ S, Red T (SumProblem T S) ∧ ¬Red (SumProblem T S) T := by
  constructor
  · intro hn T
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨T, fun S => ?_⟩
    apply Classical.byContradiction
    intro bad
    exact h ⟨S, first T S, fun hr => bad ((joinLaw.mp hr).2)⟩
  · rintro h ⟨T,ht⟩
    obtain ⟨S,_,bad⟩ := h T
    exact bad (ht _)

def aggregate (T : Problem M) (xs : List (Problem M)) := xs.foldr SumProblem T

theorem included {xs : List (Problem M)} (h : Red S T ∨ ∃ P ∈ xs, Red S P) :
    Red S (aggregate T xs) := by
  induction xs with
  | nil => simpa [aggregate] using h
  | cons P xs ih =>
    change Red S (SumProblem P (aggregate T xs))
    rcases h with e | ⟨Q,hq,e⟩
    · exact trans (ih (.inl e)) (second _ _)
    · rcases List.mem_cons.mp hq with rfl | m
      · exact trans e (first _ _)
      · exact trans (ih (.inr ⟨Q,m,e⟩)) (second _ _)

theorem finiteEscape (M : Model) :
    (¬∃ T : Problem M, ∀ S, Red S T) ↔
    ∀ T : Problem M, ∀ xs : List (Problem M), ∃ S, ¬Red S T ∧ ∀ P ∈ xs, ¬Red S P := by
  constructor
  · intro hn T xs
    obtain ⟨S,_,bad⟩ := (strict M).mp hn (aggregate T xs)
    exact ⟨_, fun h => bad (included (T := T) (.inl h)),
      fun P hp h => bad (included (T := T) (.inr ⟨P,hp,h⟩))⟩
  · rintro h ⟨T,ht⟩
    obtain ⟨S,bad,_⟩ := h T []
    exact bad (ht S)

#print axioms included
#print axioms finiteEscape
#print axioms trans
#print axioms guarded
#print axioms first
#print axioms second
#print axioms least
#print axioms joinLaw
#print axioms strict

end Search45
