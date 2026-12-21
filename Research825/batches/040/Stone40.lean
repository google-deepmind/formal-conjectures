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

namespace Stone40

abbrev Pred (X : Type) := X → Prop

structure Space (X : Type) where
  cl : Pred X → Pred X
  extensive : ∀ {p x}, p x → cl p x
  mono : ∀ {p q : Pred X}, (∀ x, p x → q x) → ∀ {x}, cl p x → cl q x
  split : ∀ {p q : Pred X} {x}, cl (fun y => p y ∨ q y) x → cl p x ∨ cl q x
  closed : ∀ {p x}, cl (cl p) x → cl p x
  haus : ∀ x y, x ≠ y → ∃ p, ¬ cl (fun z => ¬ p z) x ∧ ¬ cl p y
  compact : ∀ {J : Type} (a : J → Pred X),
    (∀ l : List J, ∃ x, ∀ j, j ∈ l → a j x) → ∃ x, ∀ j, cl (a j) x

structure Ultra (I : Type) where
  mem : Pred I → Prop
  all : mem (fun _ => True)
  up : ∀ {p q}, (∀ i, p i → q i) → mem p → mem q
  meet : ∀ {p q}, mem p → mem q → mem (fun i => p i ∧ q i)
  compl : ∀ p, mem (fun i => ¬ p i) ↔ ¬ mem p

variable {X I : Type}

def hit (r : I → X) (p : Pred I) : Pred X := fun x => ∃ i, p i ∧ r i = x

def Apart (T : Space X) (r : I → X) :=
  ∀ (p : Pred I) (x : X), T.cl (hit r p) x → ¬ T.cl (hit r (fun i => ¬ p i)) x

abbrev Core (T : Space X) (r : I → X) :=
  { x // T.cl (hit r (fun _ => True)) x }

variable {T : Space X} {r : I → X}

theorem liftHit {p q : Pred I} (h : ∀ i, p i → q i) {x}
    (hx : T.cl (hit r p) x) : T.cl (hit r q) x := by
  apply T.mono _ hx
  rintro z ⟨i,hi,e⟩
  exact ⟨i,h i hi,e⟩

theorem decideSide (sep : Apart T r) (x : Core T r) (p : Pred I) :
    T.cl (hit r (fun i => ¬ p i)) x.val ↔ ¬ T.cl (hit r p) x.val := by
  refine ⟨fun hn h => sep p _ h hn, fun hn => ?_⟩
  apply Or.resolve_left _ hn
  apply T.split
  apply T.mono _ x.property
  rintro z ⟨i,_,e⟩
  by_cases b : p i
  · exact Or.inl ⟨i,b,e⟩
  · exact Or.inr ⟨i,b,e⟩

theorem intersect (sep : Apart T r) (x : Core T r) {p q : Pred I}
    (hp : T.cl (hit r p) x.val) (hq : T.cl (hit r q) x.val) :
    T.cl (hit r (fun i => p i ∧ q i)) x.val := by
  apply Or.resolve_right _ (sep q _ hq)
  apply T.split
  apply T.mono _ hp
  rintro z ⟨i,h,e⟩
  by_cases b : q i
  · exact Or.inl ⟨i,⟨h,b⟩,e⟩
  · exact Or.inr ⟨i,b,e⟩

def code (sep : Apart T r) (x : Core T r) : Ultra I where
  mem p := T.cl (hit r p) x.val
  all := x.property
  up h := liftHit h
  meet := intersect sep x
  compl := decideSide sep x

theorem finiteHit (u : Ultra I) (l : List {p // u.mem p}) :
    ∃ i, ∀ j, j ∈ l → j.val i := by
  let holds := fun (l : List {p // u.mem p}) (i : I) => ∀ j, j ∈ l → j.val i
  have hm : u.mem (holds l) := by
    induction l with
    | nil => exact u.up (fun _ _ _ h => by cases h) u.all
    | cons j l ih =>
      apply u.up _ (u.meet j.property ih)
      intro i h k hk
      rcases List.mem_cons.mp hk with e | e
      · exact e.symm ▸ h.1
      · exact h.2 k e
  apply Classical.byContradiction
  intro hn
  apply (u.compl (holds l)).mp _ hm
  exact u.up (fun i _ h => hn ⟨i,h⟩) u.all

theorem onto (sep : Apart T r) (u : Ultra I) :
    ∃ x : Core T r, code sep x = u := by
  have fip : ∀ l : List {p // u.mem p}, ∃ x, ∀ j, j ∈ l → hit r j.val x := by
    intro l
    obtain ⟨i,h⟩ := finiteHit u l
    exact ⟨r i,fun j hj => ⟨i,h j hj,rfl⟩⟩
  obtain ⟨z,hz⟩ := T.compact (fun j : {p // u.mem p} => hit r j.val) fip
  let x : Core T r := ⟨z,hz ⟨_,u.all⟩⟩
  refine ⟨x,?_⟩
  have eq : (code sep x).mem = u.mem := by
    funext p
    apply propext
    refine ⟨fun h => ?_,fun h => hz ⟨p,h⟩⟩
    apply Classical.byContradiction
    intro n
    exact sep p z h (hz ⟨_,(u.compl p).mpr n⟩)
  cases he : code sep x
  rw [he] at eq
  cases u
  simp only [Ultra.mk.injEq]
  exact eq

theorem separate (sep : Apart T r) (x y : Core T r) (e : code sep x = code sep y) :
    x = y := by
  apply Subtype.ext
  apply Classical.byContradiction
  intro ne
  obtain ⟨p,hx,hy⟩ := T.haus x.val y.val ne
  let s := fun i => p (r i)
  have hm : (code sep x).mem s := by
    apply Classical.byContradiction
    intro n
    apply hx
    apply T.mono _ (((code sep x).compl s).mpr n)
    rintro z ⟨i,h,rfl⟩
    exact h
  rw [e] at hm
  apply hy
  apply T.mono _ hm
  rintro z ⟨i,h,rfl⟩
  exact h

theorem clopen (sep : Apart T r) (p : Pred I) :
    ∃ a b, (∀ z, T.cl a z → a z) ∧ (∀ z, T.cl b z → b z) ∧
    ∀ x : Core T r, ((code sep x).mem p ↔ a x.val) ∧ (¬ (code sep x).mem p ↔ b x.val) :=
  ⟨_,_,fun _ h => T.closed h,fun _ h => T.closed h,
    fun x => ⟨Iff.rfl,(decideSide sep x p).symm⟩⟩

def pieces (a : I → Pred X) (p : Pred I) : Pred X := fun z => ∃ i, p i ∧ a i z

theorem select (a : I → Pred X) (ne : ∀ i, ∃ z, a i z)
    (disj : ∀ p z, T.cl (pieces a p) z → ¬ T.cl (pieces a (fun i => ¬ p i)) z) :
    ∃ f : I → X, (∀ i, a i (f i)) ∧ Apart T f := by
  let f := fun i => Classical.choose (ne i)
  have pick : ∀ i, a i (f i) := fun i => Classical.choose_spec (ne i)
  have sub : ∀ (p : Pred I) z, hit f p z → pieces a p z := by
    rintro p z ⟨i,h,rfl⟩
    exact ⟨i,h,pick i⟩
  exact ⟨f,pick,fun p z h k => disj p z (T.mono (sub p) h) (T.mono (sub _) k)⟩

theorem principal (sep : Apart T r) (i : I) :
    ∃ x : Core T r, x.val = r i ∧ ∀ p, (code sep x).mem p ↔ p i := by
  let x : Core T r := ⟨r i,T.extensive ⟨i,trivial,rfl⟩⟩
  refine ⟨x,rfl,fun p => ⟨fun h => ?_,fun h => T.extensive ⟨i,h,rfl⟩⟩⟩
  apply Classical.byContradiction
  intro hn
  exact sep p (r i) h (T.extensive ⟨i,hn,rfl⟩)

#print axioms select
#print axioms principal
#print axioms liftHit
#print axioms decideSide
#print axioms intersect
#print axioms finiteHit
#print axioms onto
#print axioms separate
#print axioms clopen

end Stone40
