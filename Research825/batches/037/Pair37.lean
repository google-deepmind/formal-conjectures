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

/-! A symmetric, decodably padded normal form for pair completeness. -/
namespace Pair37

abbrev Word := List Bool
abbrev Lang := Word → Bool
abbrev ClassOf := Lang → Prop
abbrev Cost := (Word → Word) → Prop

def code : Word → Word → Word
  | [], y => false :: y
  | x :: xs, y => true :: x :: code xs y

def payload : Word → Word
  | true :: x :: xs => x :: payload xs
  | _ => []

def result : Word → Word
  | true :: _ :: xs => result xs
  | false :: xs => xs
  | _ => []

def flip : Word → Word
  | [] => []
  | b :: xs => (!b) :: xs

def send (f : Word → Word) (x : Word) : Word := true :: code x (f x)

def side (A B : Lang) : Lang
  | [] => false
  | true :: xs => A (result xs)
  | false :: xs => B (result xs)

def Pair (C : ClassOf) (A B : Lang) : Prop :=
  C A ∧ C B ∧ ∀ x, ¬(A x = true ∧ B x = true)

def Sends (A B D E : Lang) (f : Word → Word) : Prop :=
  (∀ x, A x = true → D (f x) = true) ∧ (∀ x, B x = true → E (f x) = true)

def Complete (C : ClassOf) (T : Cost) (D E : Lang) : Prop :=
  Pair C D E ∧ ∀ A B, Pair C A B → ∃ f, T f ∧ Sends A B D E f

def Normal (C : ClassOf) (T : Cost) (D E : Lang) : Prop :=
  Pair C D E ∧ (∀ x, D (flip x) = E x) ∧
  ∀ A B, Pair C A B → ∃ f : Word → Word, T f ∧ Sends A B D E f ∧
    (∀ x, payload (f x).tail = x) ∧ (∀ x, x.length < (f x).length) ∧
    (∀ x y, f x = f y → x = y)

theorem decode (x y : Word) : payload (code x y) = x ∧ result (code x y) = y := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih => simp only [code, payload, result, ih.1, ih.2, and_self]

theorem size (x y : Word) : (code x y).length = 2*x.length + y.length + 1 := by
  induction x with
  | nil => simp [code]
  | cons b xs ih =>
    simp only [code, List.length_cons, ih]
    omega

theorem flipTwice (x : Word) : flip (flip x) = x := by
  cases x with
  | nil => rfl
  | cons b xs => cases b <;> rfl

theorem exchange (A B : Lang) (x : Word) : side A B (flip x) = side B A x := by
  cases x with
  | nil => rfl
  | cons b xs => cases b <;> rfl

variable {C : ClassOf} {T : Cost} {A B D E : Lang}

theorem paired (hc : ∀ F G, C F → C G → C (side F G)) (h : Pair C D E) :
    Pair C (side D E) (side E D) := by
  refine ⟨hc D E h.1 h.2.1, hc E D h.2.1 h.1, ?_⟩
  intro x hx
  cases x with
  | nil => cases hx.1
  | cons b xs =>
    cases b
    · exact h.2.2 (result xs) ⟨hx.2, hx.1⟩
    · exact h.2.2 (result xs) hx

theorem embed {f : Word → Word} (h : Sends A B D E f) :
    Sends A B (side D E) (side E D) (send f) := by
  constructor
  · intro x hx
    simpa only [send, side, (decode x (f x)).2] using h.1 x hx
  · intro x hx
    simpa only [send, side, (decode x (f x)).2] using h.2 x hx

theorem oneToOne (f : Word → Word) (x y : Word) (h : send f x = send f y) :
    x = y := by
  have eq := congrArg (fun z : Word => payload z.tail) h
  simpa only [send, List.tail_cons, (decode x (f x)).1, (decode y (f y)).1] using eq

theorem normalize (hc : ∀ F G, C F → C G → C (side F G))
    (ht : ∀ f, T f → T (send f)) (h : Complete C T D E) :
    Normal C T (side D E) (side E D) := by
  refine ⟨paired hc h.1, exchange D E, ?_⟩
  intro X Y hxy
  obtain ⟨f, hf, hs⟩ := h.2 X Y hxy
  refine ⟨send f, ht f hf, embed hs, fun x => (decode x (f x)).1, ?_, oneToOne f⟩
  intro x
  simp only [send, List.length_cons, size]
  omega

theorem equivalence (hc : ∀ F G, C F → C G → C (side F G))
    (ht : ∀ f, T f → T (send f)) :
    (∃ D E, Complete C T D E) ↔ (∃ D E, Normal C T D E) := by
  constructor
  · rintro ⟨D,E,h⟩
    exact ⟨_,_, normalize hc ht h⟩
  · rintro ⟨D,E,h⟩
    refine ⟨D,E,h.1,?_⟩
    intro X Y hxy
    obtain ⟨f,hf,hs,_⟩ := h.2.2 X Y hxy
    exact ⟨f,hf,hs⟩

#print axioms decode
#print axioms size
#print axioms flipTwice
#print axioms exchange
#print axioms paired
#print axioms embed
#print axioms oneToOne
#print axioms normalize
#print axioms equivalence

end Pair37
