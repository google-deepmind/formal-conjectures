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

namespace Bases49

variable {X : Type}

/-- The weak base defines openness globally. Its patches need not be open. -/
structure Basis (X : Type) where
  V : X → Nat → X → Prop
  point : ∀ x n, V x n x
  down : ∀ x i j, i ≤ j → ∀ y, V x j y → V x i y

variable (b : Basis X)

def Open (U : X → Prop) := ∀ x, U x → ∃ n, ∀ y, b.V x n y → U y

def Conv (s : Nat → X) (x : X) :=
  ∀ U, Open b U → U x → ∃ n, ∀ k, n ≤ k → U (s k)

def Hausdorff := ∀ x y : X, x ≠ y →
  ∃ U W, Open b U ∧ Open b W ∧ U x ∧ W y ∧ ∀ z, U z → W z → False

def Interior (A : X → Prop) (x : X) := ∃ U, Open b U ∧ U x ∧ ∀ z, U z → A z

def Close (A : X → Prop) (x : X) := ∀ U, Open b U → U x → ∃ y, A y ∧ U y

def Step (A : X → Prop) (x : X) := ∃ s, (∀ n, A (s n)) ∧ Conv b s x

def Frechet := ∀ A x, Close b A x → Step b A x

def First := ∀ x, ∃ U : Nat → X → Prop,
  (∀ n, Open b (U n) ∧ U n x) ∧
  (∀ i j, i ≤ j → ∀ y, U j y → U i y) ∧
  ∀ W, Open b W → W x → ∃ n, ∀ y, U n y → W y

theorem avoid (h : Hausdorff b) (y : X) (s : Nat → X) (n : Nat) :
    ∃ i, ∀ k, k < n → y ≠ s k → ¬ b.V y i (s k) := by
  induction n with
  | zero => exact ⟨0,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    by_cases e : y = s n
    · refine ⟨i,fun k hk he => hi k ?_ he⟩
      have : k ≠ n := fun a => he (a.symm ▸ e)
      omega
    obtain ⟨U,W,hu,_,hy,hw,d⟩ := h y (s n) e
    obtain ⟨j,hj⟩ := hu y hy
    refine ⟨max i j, ?_⟩
    intro k hk he v
    by_cases eq : k = n
    · subst k
      exact d _ (hj _ (b.down _ _ _ (Nat.le_max_right i j) _ v)) hw
    · exact hi k (by omega) he (b.down _ _ _ (Nat.le_max_left i j) _ v)

theorem tails (h : Hausdorff b) {s : Nat → X} {x : X} (hs : Conv b s x) (m : Nat) :
    ∃ n, ∀ k, n ≤ k → b.V x m (s k) := by
  let A := fun y => ∀ k, y = s k → b.V x m (s k)
  have incl : ∀ y, b.V x m y → A y := fun _ hy _ e => e ▸ hy
  have ha : Open b A := by
    intro y hy
    by_cases eq : x = y
    · subst y
      exact ⟨m,incl⟩
    obtain ⟨U,W,hu,hw,hx,hy',d⟩ := h x y eq
    obtain ⟨n,hn⟩ := hs U hu hx
    obtain ⟨i,hi⟩ := hw _ hy'
    obtain ⟨j,hj⟩ := avoid b h y s n
    refine ⟨max i j,?_⟩
    intro z hz k e
    subst z
    by_cases eq' : y = s k
    · exact hy k eq'
    by_cases small : k < n
    · exact False.elim (hj k small eq' (b.down _ _ _ (Nat.le_max_right i j) _ hz))
    exact False.elim (d _ (hn _ (by omega)) (hi _ (b.down _ _ _ (Nat.le_max_left i j) _ hz)))
  obtain ⟨n,hn⟩ := hs A ha (incl x (b.point _ _))
  exact ⟨n,fun k hk => hn k hk k rfl⟩

theorem stepIff (h : Hausdorff b) (A : X → Prop) (x : X) :
    Step b A x ↔ ∀ n, ∃ y, A y ∧ b.V x n y := by
  constructor
  · rintro ⟨s,a,hs⟩ n
    obtain ⟨k,hk⟩ := tails b h hs n
    exact ⟨s k,a k,hk k (Nat.le_refl _)⟩
  · intro meet
    let s := fun n => Classical.choose (meet n)
    have hs : ∀ n, A (s n) ∧ b.V x n (s n) := fun n => Classical.choose_spec (meet n)
    refine ⟨s,fun n => (hs n).1,?_⟩
    intro U hu hx
    obtain ⟨n,hn⟩ := hu x hx
    exact ⟨n,fun k hk => hn _ (b.down x n k hk _ (hs k).2)⟩

theorem firstFrechet (h : First b) : Frechet b := by
  intro A x c
  obtain ⟨U,hu,hd,hb⟩ := h x
  have p := fun n => c (U n) (hu n).1 (hu n).2
  let s := fun n => Classical.choose (p n)
  have hs : ∀ n, A (s n) ∧ U n (s n) := fun n => Classical.choose_spec (p n)
  refine ⟨s,fun n => (hs n).1,?_⟩
  intro W hw hx
  obtain ⟨n,hn⟩ := hb W hw hx
  exact ⟨n,fun k hk => hn _ (hd _ _ hk _ (hs k).2)⟩

theorem firstIff (h : Hausdorff b) : First b ↔ Frechet b := by
  refine ⟨firstFrechet b,?_⟩
  intro fr x
  refine ⟨fun n => Interior b (b.V x n),?_,?_,?_⟩
  · intro n
    constructor
    · rintro y ⟨U,hu,hy,d⟩
      obtain ⟨k,hk⟩ := hu _ hy
      exact ⟨k,fun z hz => ⟨U,hu,hk z hz,d⟩⟩
    · apply Classical.byContradiction
      intro bad
      have c : Close b (fun y => ¬ b.V x n y) x := by
        intro U hu hx
        apply Classical.byContradiction
        intro no
        exact bad ⟨U,hu,hx,fun z hz => Classical.byContradiction (fun e => no ⟨z,e,hz⟩)⟩
      obtain ⟨_,e,g⟩ := (stepIff b h _ _).mp (fr _ _ c) n
      exact e g
  · rintro i j hij y ⟨U,hu,hy,d⟩
    exact ⟨U,hu,hy,fun z hz => b.down x i j hij z (d _ hz)⟩
  · intro W hw hx
    obtain ⟨n,hn⟩ := hw _ hx
    exact ⟨n,fun y ⟨_,_,hy,d⟩ => hn _ (d y hy)⟩

theorem stable (h : Hausdorff b) (A : X → Prop)
    (idempotent : ∀ x, Step b (Step b A) x → Step b A x) :
    ∀ x, Close b A x → Step b A x := by
  have op : Open b (fun y => ¬ Step b A y) := by
    intro y no
    apply Classical.byContradiction
    intro bad
    apply no
    apply idempotent
    apply (stepIff b h _ _).mpr
    intro n
    apply Classical.byContradiction
    intro miss
    exact bad ⟨n,fun z hz e => miss ⟨z,e,hz⟩⟩
  intro x c
  apply Classical.byContradiction
  intro no
  obtain ⟨y,hy,ny⟩ := c _ op no
  exact ny ((stepIff b h _ _).mpr (fun i => ⟨y,hy,b.point y i⟩))

def Fan := ∃ (x : X) (m : Nat) (y : Nat → X) (z : Nat → Nat → X),
  Conv b y x ∧ (∀ i, Conv b (z i) (y i)) ∧ ∀ i j, ¬ b.V x m (z i j)

theorem fanIff (h : Hausdorff b) : Fan b ↔ ¬ First b := by
  constructor
  · rintro ⟨x,m,y,z,hy,hz,out⟩ first
    have c : Close b (fun w => ¬ b.V x m w) x := by
      intro U hu hx
      obtain ⟨i,hi⟩ := hy _ hu hx
      obtain ⟨j,hj⟩ := hz i _ hu (hi i (Nat.le_refl _))
      exact ⟨z i j,out i j,hj j (Nat.le_refl _)⟩
    obtain ⟨_,e,g⟩ := (stepIff b h _ _).mp (firstFrechet b first _ _ c) m
    exact e g
  · intro nonfirst
    apply Classical.byContradiction
    intro nf
    apply nonfirst
    apply (firstIff b h).mpr
    intro A
    apply stable b h A
    rintro x ⟨y,rows,hy⟩
    apply (stepIff b h A x).mpr
    intro m
    apply Classical.byContradiction
    intro miss
    let z := fun i => Classical.choose (rows i)
    have hz : ∀ i, (∀ j, A (z i j)) ∧ Conv b (z i) (y i) :=
      fun i => Classical.choose_spec (rows i)
    exact nf ⟨x,m,y,z,hy,fun i => (hz i).2,fun i j e => miss ⟨_,(hz i).1 j,e⟩⟩

theorem noSelection (h : Hausdorff b) {x : X} {m : Nat} {z : Nat → Nat → X}
    (outside : ∀ i j, ¬ b.V x m (z i j)) (a d : Nat → Nat) :
    ¬ Conv b (fun n => z (a n) (d n)) x := by
  intro c
  obtain ⟨n,hn⟩ := tails b h c m
  exact outside (a n) (d n) (hn n (Nat.le_refl _))

#print axioms avoid
#print axioms tails
#print axioms stepIff
#print axioms firstFrechet
#print axioms firstIff
#print axioms stable
#print axioms fanIff
#print axioms noSelection

end Bases49
