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

namespace Model46

def Often (P : Nat → Prop) := ∀ N, ∃ n, N ≤ n ∧ P n

theorem pigeon {P : Nat → Prop} (hp : Often P) {f : Nat → Nat}
    (k : Nat) (hf : ∀ n, P n → f n < k) :
    ∃ c, c < k ∧ Often (fun n => P n ∧ f n = c) := by
  induction k generalizing P with
  | zero =>
    obtain ⟨n,_,h⟩ := hp 0
    exact False.elim (Nat.not_lt_zero _ (hf n h))
  | succ k ih =>
    by_cases h : Often (fun n => P n ∧ f n = k)
    · exact ⟨k, Nat.lt_succ_self k, h⟩
    have low : Often (fun n => P n ∧ f n < k) := by
      intro N
      apply Classical.byContradiction
      intro bad
      apply h
      intro M
      obtain ⟨n, hn, e⟩ := hp (max M N)
      obtain ⟨a,b⟩ := Nat.max_le.mp hn
      have ne : ¬ f n < k := fun he => bad ⟨n,b,e,he⟩
      have l := hf n e
      exact ⟨n,a,e,by omega⟩
    obtain ⟨c,hc,occ⟩ := ih low (fun _ z => z.2)
    refine ⟨c,Nat.lt_succ_of_lt hc,?_⟩
    intro N
    obtain ⟨n,b,⟨e,_⟩,he⟩ := occ N
    exact ⟨n,b,e,he⟩

structure Stage where
  live : Nat → Prop
  many : Often live

variable {k : Nat} {F : Nat → Nat → Nat}

theorem split (h : ∀ n x, F n x < k) (s : Stage) (x : Nat) :
    ∃ c, c < k ∧ Often (fun n => s.live n ∧ F n x = c) :=
  pigeon s.many k (fun n _ => h n x)

noncomputable def stage (h : ∀ n x, F n x < k) : Nat → Stage
  | 0 => ⟨fun _ => True, fun N => ⟨N, Nat.le_refl _, trivial⟩⟩
  | x+1 =>
    let s := stage h x
    ⟨_, (Classical.choose_spec (split h s x)).2⟩

noncomputable def color (h : ∀ n x, F n x < k) (x : Nat) :=
  Classical.choose (split h (stage h x) x)

theorem bound (h : ∀ n x, F n x < k) (x : Nat) : color h x < k :=
  (Classical.choose_spec (split h (stage h x) x)).1

theorem keep (h : ∀ n x, F n x < k) {x n : Nat} (a : (stage h (x+1)).live n) :
    (stage h x).live n ∧ F n x = color h x := by
  rw [stage] at a
  exact a

theorem nested (h : ∀ n x, F n x < k) {i j n : Nat} (a : i ≤ j) :
    (stage h j).live n → (stage h i).live n := by
  induction a with
  | refl => exact id
  | step _ ih => exact fun b => ih (keep h b).1

theorem diagonal (h : ∀ n x, F n x < k) (x y : Nat) :
    ∃ n, x < n ∧ y < n ∧ F n x = color h x ∧ F n y = color h y := by
  obtain ⟨n,b,e⟩ := (stage h (max (x+1) (y+1))).many (max (x+1) (y+1))
  obtain ⟨hx,hy⟩ := Nat.max_le.mp b
  exact ⟨n,hx,hy,(keep h (nested h (Nat.le_max_left _ _) e)).2,
    (keep h (nested h (Nat.le_max_right _ _) e)).2⟩

variable {V I : Type}

theorem compact (adj : V → V → Prop) (part : V → I) (idx : V → Nat)
    (same : ∀ x y, adj x y → part x = part y)
    (localPlan : ∀ i : I, ∀ n : Nat, ∃ f : Nat → Nat, (∀ x, f x < k) ∧
      ∀ x y, adj x y → part x = i → idx x < n → idx y < n → f (idx x) ≠ f (idx y)) :
    ∃ c : V → Nat, (∀ x, c x < k) ∧ ∀ x y, adj x y → c x ≠ c y := by
  let plans := fun i n => Classical.choose (localPlan i n)
  have h : ∀ i n x, plans i n x < k :=
    fun i n => (Classical.choose_spec (localPlan i n)).1
  refine ⟨fun x => color (h (part x)) (idx x), fun _ => bound _ _, ?_⟩
  intro x y he
  dsimp only
  rw [← same x y he]
  obtain ⟨n,hx,hy,a,b⟩ := diagonal (h (part x)) (idx x) (idx y)
  rw [← a, ← b]
  exact (Classical.choose_spec (localPlan (part x) n)).2 x y he rfl hx hy

theorem reed (adj : V → V → Prop) (part : V → I) (idx : V → Nat)
    (same : ∀ x y, adj x y → part x = part y) (w d : Nat)
    (finitePlan : ∀ i : I, ∀ n : Nat, ∃ a b m : Nat, a ≤ w ∧ b ≤ d ∧
      2*m ≤ a+b+2 ∧ ∃ f : Nat → Nat, (∀ x, x < n → f x < m) ∧
      ∀ x y, adj x y → part x = i → idx x < n → idx y < n → f (idx x) ≠ f (idx y)) :
    ∃ k : Nat, 2*k ≤ w+d+2 ∧ ∃ c : V → Nat, (∀ x, c x < k) ∧
      ∀ x y, adj x y → c x ≠ c y := by
  refine ⟨(w+d+2)/2, by omega, compact adj part idx same ?_⟩
  intro i n
  obtain ⟨a,b,m,ha,hb,hm,f,boundF,hf⟩ := finitePlan i n
  refine ⟨fun x => if x < n then f x else 0, ?_, ?_⟩
  · intro x
    dsimp only
    by_cases h : x < n
    · have hfx := boundF x h
      rw [if_pos h]
      omega
    · rw [if_neg h]
      omega
  · intro x y he hi hx hy
    dsimp only
    rw [if_pos hx, if_pos hy]
    exact hf x y he hi hx hy

#print axioms reed
#print axioms pigeon
#print axioms split
#print axioms bound
#print axioms keep
#print axioms nested
#print axioms diagonal
#print axioms compact

end Model46
