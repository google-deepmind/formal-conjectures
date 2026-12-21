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

/-! A packing bound for Green 50, via intersecting pairs on twelve letters. -/
namespace Batch14

theorem size_le {α : Type} [DecidableEq α] (l s : List α)
    (nd : l.Nodup) (sub : ∀ i ∈ l, i ∈ s) : l.length ≤ s.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hna, hn⟩ := List.nodup_cons.mp nd
    have ha := sub a (by simp)
    have h := ih (s.erase a) hn (by
      intro i hi
      have ne : i ≠ a := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub i (List.mem_cons_of_mem _ hi)))
    rw [List.length_erase_of_mem ha] at h
    cases s with
    | nil => simp at ha
    | cons => simp only [List.length_cons] at *; omega

abbrev Edge := Nat × Nat

def hits (e : Edge) (x : Nat) := e.1 = x ∨ e.2 = x
def meets (e f : Edge) := hits e f.1 ∨ hits e f.2
def canon (x y : Nat) : Edge := (min x y, max x y)

theorem canon_of_hits (e : Edge) (x y : Nat) (he : e.1 < e.2)
    (hx : hits e x) (hy : hits e y) (hne : y ≠ x) : e = canon x y := by
  unfold hits at *
  apply Prod.ext <;> simp only [canon] <;> omega

theorem star (E : List Edge) (x : Nat) (nd : E.Nodup)
    (valid : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 12)
    (hx : x < 12) (all : ∀ e ∈ E, hits e x) : E.length ≤ 11 := by
  let s := (List.range 12).erase x
  have hs : s.length = 11 := List.length_erase_of_mem (List.mem_range.mpr hx) |>.trans
    (by simp)
  have sub : ∀ e ∈ E, e ∈ s.map (canon x) := by
    intro e he
    have hv := valid e he
    have ht := all e he
    let y := if e.1 = x then e.2 else e.1
    have hy : hits e y ∧ y ≠ x ∧ y < 12 := by
      unfold hits at *
      unfold y
      split <;> omega
    exact List.mem_map.mpr ⟨y, (List.mem_erase_of_ne hy.2.1).mpr
      (List.mem_range.mpr hy.2.2), (canon_of_hits e x y hv.1 ht hy.1 hy.2.1).symm⟩
  have h := size_le E _ nd sub
  rw [List.length_map, hs] at h
  exact h

theorem blocked (e f : Edge) (x : Nat) (he : e.1 < e.2) (hx : hits e x)
    (hf : ¬ hits f x) (hm : meets e f) :
    e = canon x f.1 ∨ e = canon x f.2 := by
  rcases hm with hm|hm
  · exact .inl (canon_of_hits e _ _ he hx hm (fun h => hf (.inl h)))
  · exact .inr (canon_of_hits e _ _ he hx hm (fun h => hf (.inr h)))

theorem intersecting (E : List Edge) (nd : E.Nodup)
    (valid : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 12)
    (meet : ∀ e ∈ E, ∀ f ∈ E, meets e f) : E.length ≤ 11 := by
  by_cases ex : ∃ e, e ∈ E
  · obtain ⟨z,hz⟩ := ex
    have vz := valid z hz
    by_cases h : ∃ f ∈ E, ¬ hits f z.1
    · obtain ⟨f,hf,hfx⟩ := h
      by_cases k : ∃ g ∈ E, ¬ hits g z.2
      · obtain ⟨g,hg,hgy⟩ := k
        have sub : ∀ e ∈ E, e ∈ [canon z.1 f.1, canon z.1 f.2,
            canon z.2 g.1, canon z.2 g.2] := by
          intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases meet e he z hz with h|h
          · exact Or.imp_right Or.inl (blocked e f z.1 (valid e he).1 h hfx (meet e he f hf))
          · exact .inr (.inr (blocked e g z.2 (valid e he).1 h hgy (meet e he g hg)))
        exact Nat.le_trans (size_le E _ nd sub) (by simp)
      · exact star E z.2 nd valid vz.2 (fun e he => Classical.byContradiction
          (fun h => k ⟨e,he,h⟩))
    · exact star E z.1 nd valid (by omega) (fun e he => Classical.byContradiction
        (fun hn => h ⟨e,he,hn⟩))
  · cases E with
    | nil => simp
    | cons e l => exact False.elim (ex ⟨e, by simp⟩)

variable {I X : Type}

def total (rows : List I) (cols : List X) (p : I → X → Bool) : Nat :=
  (rows.map fun i => cols.countP (p i)).sum

theorem col_step (rows : List I) (x : X) (cols : List X)
    (p : I → X → Bool) :
    total rows (x :: cols) p = rows.countP (fun i => p i x) + total rows cols p := by
  induction rows with
  | nil => simp [total]
  | cons i l ih =>
    simp only [total, List.map_cons, List.sum_cons, List.countP_cons] at *
    omega

theorem row_total (rows : List I) (cols : List X)
    (p : I → X → Bool) (a : Nat) (h : ∀ i ∈ rows, cols.countP (p i) = a) :
    total rows cols p = rows.length * a := by
  induction rows with
  | nil => simp [total]
  | cons i l ih =>
    have h' := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have hi := h i (by simp)
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

/-- After translating one mask to zero, each other mask is a pair of letters. -/
def LocalPairs (n : Nat) : Prop :=
  n = 0 ∨ ∃ E : List Edge, n = E.length + 1 ∧ E.Nodup ∧
    (∀ e ∈ E, e.1 < e.2 ∧ e.2 < 12) ∧ (∀ e ∈ E, ∀ f ∈ E, meets e f)

theorem packing (rows : List I) (cols : List X) (p : I → X → Bool)
    (h : ∀ x ∈ cols, LocalPairs (rows.countP fun i => p i x)) :
    total rows cols p ≤ 12 * cols.length := by
  induction cols with
  | nil => rw [row_total rows [] p 0 (by simp)]; simp
  | cons x l ih =>
    have h' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [col_step, List.length_cons, Nat.mul_succ]
    rcases h x (by simp) with hz|⟨E,he,nd,hv,hm⟩
    · omega
    · have hsize := intersecting E nd hv hm
      omega

theorem density (rows : List I) (cols : List X) (p : I → X → Bool)
    (a : Nat) (size : rows.length = 2048)
    (hrow : ∀ i ∈ rows, cols.countP (p i) = a)
    (hcol : ∀ x ∈ cols, LocalPairs (rows.countP fun i => p i x)) :
    512 * a ≤ 3 * cols.length := by
  have h := packing rows cols p hcol
  rw [row_total rows cols p a hrow, size] at h
  omega


def Diff (bits : I → Nat → Bool) (u v : I) (e : Edge) : Prop :=
  e.1 < e.2 ∧ e.2 < 12 ∧ ∀ t < 12, (bits u t ≠ bits v t ↔ hits e t)

theorem overlap (bits : I → Nat → Bool) (r u v : I) (e f g : Edge)
    (hu : Diff bits r u e) (hv : Diff bits r v f) (hw : Diff bits u v g) :
    meets e f := by
  apply Classical.byContradiction
  intro hn
  have avoid : ∀ t, hits e t → ¬ hits f t := by
    intro t he hf
    apply hn
    rcases hf with h|h
    · exact .inl (h.symm ▸ he)
    · exact .inr (h.symm ▸ he)
  have he : ∀ t, hits e t → hits g t := by
    intro t h
    have ht : t < 12 := by
      have h₁ := hu.1
      have h₂ := hu.2.1
      unfold hits at h
      omega
    have eq := Classical.byContradiction (fun h' => avoid t h ((hv.2.2 t ht).mp h'))
    exact (hw.2.2 t ht).mp (fun h' => ((hu.2.2 t ht).mpr h) (eq.trans h'.symm))
  have hf : hits g f.1 := by
    have ht := Nat.lt_trans hv.1 hv.2.1
    have h : ¬ hits e f.1 := fun h => avoid f.1 h (.inl rfl)
    have eq := Classical.byContradiction (fun h' => h ((hu.2.2 f.1 ht).mp h'))
    exact (hw.2.2 f.1 ht).mp (fun h' => ((hv.2.2 f.1 ht).mpr (.inl rfl)) (eq.trans h'))
  have h₁ := he e.1 (.inl rfl)
  have h₂ := he e.2 (.inr rfl)
  have h₃ := hu.1
  unfold meets hits at hn
  unfold hits at hf h₁ h₂
  omega

theorem fiber (bits : I → Nat → Bool) (l : List I) (nd : l.Nodup)
    (diff : ∀ u ∈ l, ∀ v ∈ l, u ≠ v → ∃ e, Diff bits u v e) :
    LocalPairs l.length := by
  classical
  cases l with
  | nil => exact .inl rfl
  | cons r l =>
    obtain ⟨nr, nl⟩ := List.nodup_cons.mp nd
    have hr : ∀ u, ∃ e, u ∈ l → Diff bits r u e := by
      intro u
      by_cases h : u ∈ l
      · obtain ⟨e,he⟩ := diff r (by simp) u (by simp [h]) (by rintro rfl; contradiction)
        exact ⟨e, fun _ => he⟩
      · exact ⟨(0,1), fun hu => False.elim (h hu)⟩
    let m := fun u => Classical.choose (hr u)
    have hm : ∀ u ∈ l, Diff bits r u (m u) := fun u => Classical.choose_spec (hr u)
    right
    refine ⟨l.map m, by simp, ?_, ?_, ?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nl
      intro u v hu hv hne heq
      obtain ⟨e,hd⟩ := diff u (by simp [hu]) v (by simp [hv]) hne
      have ht := Nat.lt_trans hd.1 hd.2.1
      have hh := (hm u hu).2.2 e.1 ht
      rw [heq, ← (hm v hv).2.2 e.1 ht] at hh
      have hf := (hd.2.2 e.1 ht).mpr (.inl rfl)
      cases h : bits r e.1 <;> cases i : bits u e.1 <;> cases j : bits v e.1 <;>
        simp_all only [h, i, j, ne_eq, not_true_eq_false, Bool.false_eq_true,
          Bool.true_eq_false, not_false_eq_true, iff_false, iff_true, false_iff, true_iff]
    · intro e he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      exact ⟨(hm u hu).1,(hm u hu).2.1⟩
    · intro e he f hf
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
      by_cases h : u = v
      · subst v; exact .inl (.inl rfl)
      obtain ⟨g,hg⟩ := diff u (by simp [hu]) v (by simp [hv]) h
      exact overlap bits r u v _ _ _ (hm u hu) (hm v hv) hg


theorem mask_bound (rows : List I) (cols : List X) (p : I → X → Bool)
    (bits : I → Nat → Bool) (a : Nat) (size : rows.length = 2048) (nd : rows.Nodup)
    (hrow : ∀ i ∈ rows, cols.countP (p i) = a)
    (hd : ∀ x ∈ cols, ∀ u ∈ rows, ∀ v ∈ rows, u ≠ v →
      p u x = true → p v x = true → ∃ e, Diff bits u v e) :
    512 * a ≤ 3 * cols.length := by
  apply density rows cols p a size hrow
  intro x hx
  rw [List.countP_eq_length_filter]
  apply fiber bits _ (List.Pairwise.filter _ nd)
  intro u hu v hv hne
  obtain ⟨hu,hu'⟩ := List.mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := List.mem_filter.mp hv
  exact hd x hx u hu v hv hne hu' hv'

#print axioms size_le
#print axioms canon_of_hits
#print axioms star
#print axioms blocked
#print axioms intersecting
#print axioms col_step
#print axioms row_total
#print axioms packing
#print axioms density
#print axioms overlap
#print axioms fiber
#print axioms mask_bound
end Batch14
