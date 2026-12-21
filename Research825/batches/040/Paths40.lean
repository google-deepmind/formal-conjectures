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

namespace Paths40

structure OrderData (I : Type) where
  le : I → I → Prop
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  total : ∀ i j, le i j ∨ le j i

variable {I : Type} {o : OrderData I}

structure Node (o : OrderData I) where
  top : I
  mem : I → Prop
  last : mem top
  bound : ∀ i, mem i → o.le i top

def code (A : I → Prop) (s : Node o) : Prop :=
  ∀ i, o.le i s.top → (s.mem i ↔ A i)

def pref (s t : Node o) : Prop := code t.mem s

def path (C : Node o → Prop) : Prop :=
  (∀ s t, C t → pref s t → C s) ∧ (∀ s t, C s → C t → pref s t ∨ pref t s)

def joinPath (C : Node o → Prop) (i : I) := ∃ s, C s ∧ s.mem i

theorem restrictCode {A : I → Prop} {s t : Node o} (ht : code A t)
    (h : pref s t) : code A s := by
  have b := t.bound s.top ((h _ (o.refl _)).mp s.last)
  exact fun i hi => (h i hi).trans (ht i (o.trans hi b))

theorem common {A : I → Prop} {s t : Node o} (hs : code A s) (ht : code A t)
    (h : o.le s.top t.top) : pref s t :=
  fun i hi => (hs i hi).trans (ht i (o.trans hi h)).symm

theorem isPath (o : OrderData I) (A : I → Prop) : path (code (o := o) A) := by
  refine ⟨fun _ _ ht h => restrictCode ht h, ?_⟩
  intro s t hs ht
  exact (o.total s.top t.top).imp (common hs ht) (common ht hs)

theorem recover (o : OrderData I) (A : I → Prop) :
    joinPath (code (o := o) A) = A := by
  funext i
  apply propext
  constructor
  · rintro ⟨s, hs, hi⟩
    exact (hs i (s.bound _ hi)).mp hi
  · intro hi
    let s : Node o := ⟨i, fun j => o.le j i ∧ A j, ⟨o.refl _, hi⟩, fun _ hj => hj.1⟩
    exact ⟨s, fun _ b => ⟨fun h => h.2, fun h => ⟨b,h⟩⟩, s.last⟩

theorem restore {C : Node o → Prop} (hc : path C) : code (joinPath C) = C := by
  have good : ∀ s, C s → code (joinPath C) s := by
    intro s hs i hi
    refine ⟨fun h => ⟨s, hs, h⟩, ?_⟩
    rintro ⟨t, ht, h⟩
    cases hc.2 s t hs ht with
    | inl a => exact (a i hi).mpr h
    | inr b => exact (b i (t.bound _ h)).mp h
  funext s
  apply propext
  refine ⟨fun h => ?_, good s⟩
  obtain ⟨t, ht, b⟩ := (h _ (o.refl _)).mp s.last
  exact hc.1 s t ht (common h (good t ht) (t.bound _ b))

theorem indistinguishable
    (cof : ∀ f : Nat → I, ∃ b, ∀ n, ¬o.le b (f n))
    (A : I → Prop) (tests : Nat → Node o) :
    ∃ B, B ≠ A ∧ ∀ n, code A (tests n) ↔ code B (tests n) := by
  obtain ⟨b, hb⟩ := cof (fun n => (tests n).top)
  let B := fun i => (i = b ∧ ¬A i) ∨ (i ≠ b ∧ A i)
  refine ⟨B, ?_, ?_⟩
  · intro e
    have eq : B b ↔ ¬A b := by simp [B]
    rw [e] at eq
    exact (fun h => (eq.mp h) h) (eq.mpr (fun h => (eq.mp h) h))
  · intro n
    have eq : ∀ i, o.le i (tests n).top → (B i ↔ A i) := by
      intro i hi
      have ne : i ≠ b := fun he => hb n (he ▸ hi)
      simp [B, ne]
    exact ⟨fun h i hi => (h i hi).trans (eq i hi).symm,
      fun h i hi => (h i hi).trans (eq i hi)⟩

variable {D : Type}

/-- Every nonempty trace is the intersection of all cones containing two sample points. -/
theorem tracePair
    (least : ∀ p : I → Prop, (∃ i, p i) → ∃ i, p i ∧ ∀ j, p j → o.le i j)
    (F : D → I → Prop) (s : Node o) (d : D) (hd : code (F d) s) :
    ∃ e : D, ∀ y : D, code (F y) s ↔
      ∀ t : Node o, code (F d) t → code (F e) t → code (F y) t := by
  let loss := fun i => ∃ t : Node o, t.top = i ∧ code (F d) t ∧
    ∃ y, code (F y) s ∧ ¬code (F y) t
  have key : ∃ e : D, code (F e) s ∧ ∀ t : Node o, code (F d) t →
      code (F e) t → ¬∃ y, code (F y) s ∧ ¬code (F y) t := by
    by_cases h : ∃ i, loss i
    · obtain ⟨i, ⟨t, heq, ht, e, es, et⟩, lb⟩ := least loss h
      refine ⟨e, es, ?_⟩
      intro u hu eu bad
      have b : o.le t.top u.top := heq.symm ▸ lb u.top ⟨u, rfl, hu, bad⟩
      exact et (restrictCode eu (common ht hu b))
    · exact ⟨d, hd, fun t ht _ bad => h ⟨t.top, t, rfl, ht, bad⟩⟩
  obtain ⟨e, es, he⟩ := key
  refine ⟨e, fun y => ⟨?_, fun hall => hall s hd es⟩⟩
  intro ys t td te
  exact Classical.byContradiction fun hn => he t td te ⟨y, ys, hn⟩

#print axioms restrictCode
#print axioms common
#print axioms isPath
#print axioms recover
#print axioms restore
#print axioms indistinguishable
#print axioms tracePair

end Paths40
