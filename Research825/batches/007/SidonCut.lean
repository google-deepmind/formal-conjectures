import Std

/-! A cyclic difference set, cut after an empty arc, gives integer Sidon marks.
The cut position, gap and modular difference property are supplied by the caller. -/
namespace SidonCut

def mark (v t x : Int) : Int := (x - t) % v + 1

theorem difference (v t x y : Int) :
    (mark v t x - mark v t y) % v = (x - y) % v := by
  unfold mark
  have h : (x - t) % v + 1 - ((y - t) % v + 1) = (x - t) % v - (y - t) % v := by omega
  rw [h, ← Int.sub_emod, show x - t - (y - t) = x - y by omega]

theorem cut {k : Nat} (d : Fin k → Int) (v t G : Int) (hv : 0 < v)
    (gap : ∀ i, (d i - t) % v ≤ v - G)
    (unique : ∀ i j r s, i ≠ j → r ≠ s →
      (d i - d j) % v = (d r - d s) % v → i = r ∧ j = s) :
    let a := fun i => mark v t (d i)
    (∀ i, 1 ≤ a i ∧ a i ≤ v - G + 1) ∧
    (∀ i j, a i = a j → i = j) ∧
    (∀ i j r s, a i + a j = a r + a s →
      (i = r ∧ j = s) ∨ (i = s ∧ j = r)) := by
  let a := fun i => mark v t (d i)
  have transfer : ∀ i j r s, i ≠ j → r ≠ s →
      a i - a j = a r - a s → i = r ∧ j = s := by
    intro i j r s ij rs h
    apply unique i j r s ij rs
    rw [← difference v t (d i) (d j), ← difference v t (d r) (d s), h]
  have inj : ∀ i j, a i = a j → i = j := by
    intro i j h
    by_cases ij : i = j
    · exact ij
    · exact (transfer i j j i ij (Ne.symm ij) (by omega)).1
  refine ⟨?_, inj, ?_⟩
  · intro i
    have low := Int.emod_nonneg (d i - t) (by omega : v ≠ 0)
    have hi := gap i
    change 1 ≤ (d i - t) % v + 1 ∧ (d i - t) % v + 1 ≤ v - G + 1
    omega
  · intro i j r s h
    change a i + a j = a r + a s at h
    by_cases ir : i = r
    · subst r
      exact Or.inl ⟨rfl, inj j s (by omega)⟩
    · have sj : s ≠ j := by
        intro e
        subst s
        exact ir (inj i r (by omega))
      have u := transfer i r s j ir sj (by omega)
      exact Or.inr ⟨u.1, u.2.symm⟩

#print axioms difference
#print axioms cut
end SidonCut
