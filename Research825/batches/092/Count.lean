import FormalConjectures.Wikipedia.Mersenne

/-! Characterization of infinitude by failure of eventual stabilization. -/

namespace Batch092

open Mersenne

theorem jump (p : ℕ) :
    mersenneExponentCount (p+1) =
      mersenneExponentCount p + if (mersenne p).Prime then 1 else 0 := by
  unfold mersenneExponentCount
  rw [Nat.count_succ]

theorem infinite_iff :
    Set.Infinite {p : ℕ | (mersenne p).Prime} ↔
      ∀ N : ℕ, ∃ p ≥ N, mersenneExponentCount p < mersenneExponentCount (p+1) := by
  constructor
  · intro h N
    obtain ⟨p, hp, hn⟩ := h.exists_gt N
    refine ⟨p, hn.le, ?_⟩
    change (mersenne p).Prime at hp
    rw [jump, ite_eq_left hp]
    omega
  · intro h hf
    obtain ⟨N, hN⟩ := hf.bddAbove
    obtain ⟨p, hp, hj⟩ := h (N+1)
    by_cases hm : (mersenne p).Prime
    · have hle : p ≤ N := hN (show p ∈ {p : ℕ | (mersenne p).Prime} from hm)
      omega
    · rw [jump, ite_eq_right hm] at hj
      omega

#print axioms jump
#print axioms infinite_iff

end Batch092
