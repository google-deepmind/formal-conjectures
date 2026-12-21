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

namespace Cyclic48

variable {q : Nat} {V : Type}

/-- Move x forward i positions in the cyclic host. -/
def rot (i x : Fin q) : Fin q :=
  ⟨if i.val + x.val < q then i.val + x.val else i.val + x.val - q,
    by split <;> omega⟩

/-- The oriented gap from x to y. -/
def gap (x y : Fin q) : Fin q :=
  ⟨if x.val ≤ y.val then y.val - x.val else q + y.val - x.val,
    by split <;> omega⟩

theorem rotLeft (i x y : Fin q) (e : rot i x = rot i y) : x = y := by
  have v := congrArg Fin.val e
  apply Fin.ext
  simp only [rot] at v
  split at v <;> split at v <;> omega

theorem rotRight (i j x : Fin q) (e : rot i x = rot j x) : i = j := by
  have v := congrArg Fin.val e
  apply Fin.ext
  simp only [rot] at v
  split at v <;> split at v <;> omega

theorem align (x y : Fin q) : rot (gap x y) x = y := by
  apply Fin.ext
  simp only [rot, gap]
  split <;> split <;> omega

theorem commute (i j x : Fin q) : rot i (rot j x) = rot j (rot i x) := by
  apply Fin.ext
  simp only [rot]
  split <;> split <;> split <;> split <;> omega

theorem invariant (i x y : Fin q) : gap (rot i x) (rot i y) = gap x y := by
  apply rotRight _ _ (rot i x)
  rw [align, commute, align]

theorem gapPositive (x y : Fin q) (h : x ≠ y) : 0 < (gap x y).val := by
  simp only [gap]
  split <;> omega

theorem origin (d : Fin q) : gap ⟨0, Nat.zero_lt_of_lt d.isLt⟩ d = d := by
  apply Fin.ext
  simp [gap]

def OneToOne (f : V → Fin q) : Prop := ∀ u v, f u = f v → u = v
def moved (f : V → Fin q) (i : Fin q) (u : V) := rot i (f u)

def Image (E : V → V → Prop) (f : V → Fin q) (x y : Fin q) : Prop :=
  ∃ u v, E u v ∧ f u = x ∧ f v = y

def UniqueGaps (E : V → V → Prop) (f : V → Fin q) : Prop :=
  ∀ a b c d, E a b → E c d → gap (f a) (f b) = gap (f c) (f d) → a = c ∧ b = d

def FullGaps (E : V → V → Prop) (f : V → Fin q) : Prop :=
  ∀ d : Fin q, 0 < d.val → ∃ a b, E a b ∧ gap (f a) (f b) = d

def Apart (E : V → V → Prop) (g : Fin q → V → Fin q) : Prop :=
  ∀ i j x y, Image E (g i) x y → Image E (g j) x y → i = j

def Covers (E : V → V → Prop) (g : Fin q → V → Fin q) : Prop :=
  ∀ x y, x ≠ y → ∃ i, Image E (g i) x y

variable {E : V → V → Prop} {f : V → Fin q}

theorem embeds (hf : OneToOne f) (i : Fin q) : OneToOne (moved f i) :=
  fun a b e => hf a b (rotLeft i _ _ e)

theorem disjointIff (hf : OneToOne f) : Apart E (moved f) ↔ UniqueGaps E f := by
  constructor
  · intro h a b c d hab hcd e
    let i := gap (f a) (f c)
    let j := gap (f c) (f c)
    have ac : moved f i a = f c := align _ _
    have cc : moved f j c = f c := align _ _
    have bd : moved f i b = f d := by
      have g := invariant i (f a) (f b)
      change gap (moved f i a) (moved f i b) = _ at g
      rw [ac,e] at g
      have r := align (f c) (moved f i b)
      rw [g,align] at r
      exact r.symm
    have dd : moved f j d = f d := by
      have g := invariant j (f c) (f d)
      change gap (moved f j c) (moved f j d) = _ at g
      rw [cc] at g
      have r := align (f c) (moved f j d)
      rw [g,align] at r
      exact r.symm
    have eq := h i j (f c) (f d) ⟨a,b,hab,ac,bd⟩ ⟨c,d,hcd,cc,dd⟩
    rw [eq] at ac bd
    exact ⟨embeds hf j a c (ac.trans cc.symm), embeds hf j b d (bd.trans dd.symm)⟩
  · rintro h i j x y ⟨a,b,hab,ha,hb⟩ ⟨c,d,hcd,hc,hd⟩
    have e : gap (f a) (f b) = gap (f c) (f d) := by
      rw [← invariant i (f a) (f b), ← invariant j (f c) (f d)]
      unfold moved at ha hb hc hd
      rw [ha,hb,hc,hd]
    obtain ⟨rfl,_⟩ := h a b c d hab hcd e
    exact rotRight i j (f a) (ha.trans hc.symm)

theorem coverIff : Covers E (moved f) ↔ FullGaps E f := by
  constructor
  · intro h d hd
    let z : Fin q := ⟨0, by omega⟩
    have hne : z ≠ d := by
      intro e
      have t : 0 = d.val := congrArg Fin.val e
      omega
    obtain ⟨i,a,b,hab,ha,hb⟩ := h z d hne
    refine ⟨a,b,hab,?_⟩
    unfold moved at ha hb
    rw [← invariant i, ha, hb]
    exact origin d
  · intro h x y hxy
    obtain ⟨a,b,hab,e⟩ := h (gap x y) (gapPositive x y hxy)
    let i := gap (f a) x
    have ax : rot i (f a) = x := align _ _
    refine ⟨i,a,b,hab,ax,?_⟩
    have g := invariant i (f a) (f b)
    rw [ax, e] at g
    have r := align x (rot i (f b))
    rw [g,align] at r
    exact r.symm

theorem decomposition {n : Nat} {base : V → Fin (2*n+1)}
    (hf : OneToOne base) (hu : UniqueGaps E base) (hc : FullGaps E base) :
    ∃ g : Fin (2*n+1) → V → Fin (2*n+1),
      (∀ i, OneToOne (g i)) ∧ Apart E g ∧ Covers E g :=
  ⟨moved base, embeds hf, (disjointIff hf).mpr hu, coverIff.mpr hc⟩

#print axioms rotLeft
#print axioms rotRight
#print axioms align
#print axioms commute
#print axioms invariant
#print axioms gapPositive
#print axioms origin
#print axioms embeds
#print axioms disjointIff
#print axioms coverIff
#print axioms decomposition

end Cyclic48
